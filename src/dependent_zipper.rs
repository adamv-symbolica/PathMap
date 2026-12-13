
use crate::alloc::{GlobalAlloc, global_alloc};
use crate::PathMap;

// note, this is almost identical in implementation to ProductZipperG
// It's very likely, for maintainability, we'll want to implement ProductZipperG as a simple policy over DependentProductZipperG
// However, all my attempts at this failed so far because of the enroll enter/exit closure types in the struct
use crate::utils::ByteMask;
use crate::zipper::*;


/// A [Zipper] type that moves through a Cartesian product trie created by extending each path in a primary
/// trie with the computed virtual trie, doing it recursively for all returned tries
///
/// Compared to [ProductZipperG], this allows the factors zippers to be calculated on the fly, and depend on the prefix.
///
/// GOAT: The shape of this API is still experimental.  Creating new owned zippers is not great for performance and
/// there is probably a design that allows mutable references to be returned from an object with an appropriate lifetime.
#[derive(Clone)]
pub struct DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
{
    factor_paths: Vec<usize>,
    path: Vec<u8>,
    root_len: usize,
    primary: PrimaryZ,
    secondary: Vec<SecondaryZ>,
    enroll_payload: Option<C>,
    enroll: F,
    _marker: core::marker::PhantomData<(&'trie V, F)>
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperMoving,
{
    /// Creates a new `DependentProductZipperG` from the provided enroll function.
    ///
    /// The callback runs on arrival at a stitch point, including at construction
    /// or reset if the primary starts at a leaf. It must eventually return `None`
    /// or a factor with children when offered consecutive zero-length factors.
    /// A failed exact descent restores the focus and retains changes to the payload.
    pub fn new_enroll(primary: PrimaryZ, enroll_payload: C, enroll: F) -> Self
        where
            PrimaryZ: ZipperAbsolutePath + ZipperValues<V>
    {
        let mut zipper = Self {
            factor_paths: Vec::new(),
            path: primary.origin_path().to_vec(),
            root_len: primary.root_prefix_path().len(),
            primary: primary,
            secondary: vec![],
            enroll_payload: Some(enroll_payload),
            enroll,
            _marker: core::marker::PhantomData,
        };
        zipper.enter_factors();
        zipper
    }

    /// Returns the index of the factor containing the `DependentProductZipperG` focus
    ///
    /// Returns `0` if the focus is in the primary factor.  The returned value will always be
    /// `zipper.focus_factor() < zipper.factor_count()`.
    pub fn focus_factor(&self) -> usize {
        self.factor_idx(true).map_or(0, |x| x + 1)
    }

    /// Actual focus factor calculation.
    /// Returns a valid index into `self.factor_paths`, truncating to parents if requested.
    fn factor_idx(&self, truncate_up: bool) -> Option<usize> {
        debug_assert_eq!(self.factor_paths.len(), self.secondary.len(),
            "factor_paths and secondary must stay in step");
        let len = self.depth();
        let mut factor = self.factor_paths.len().checked_sub(1)?;
        while truncate_up && self.factor_paths[factor] == len {
            factor = factor.checked_sub(1)?;
        }
        Some(factor)
    }

    /// Returns the offsets in [path](ZipperPath::path) where the entered secondary factors start.
    ///
    /// At a stitch point a following factor may start at the current depth, while
    /// [`focus_factor`](Self::focus_factor) still identifies the factor supplying the value.
    /// Multiple zero-length factors can share an offset.
    ///
    /// Add the length of [`root_prefix_path`](ZipperAbsolutePath::root_prefix_path)
    /// to convert these to offsets in [`origin_path`](ZipperAbsolutePath::origin_path).
    pub fn path_indices(&self) -> &[usize] {
        &self.factor_paths
    }

    /// Returns `true` if the last active factor zipper is positioned at the end of a valid path
    /// (i.e. a stitch point to the next zipper)
    fn is_path_end(&self) -> bool {
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_count() == 0 && self.secondary[idx].path_exists()
        } else {
            self.primary.child_count() == 0 && self.primary.path_exists()
        }
    }

    /// Remove top factors if they are at root
    fn exit_factors(&mut self) -> bool {
        let len = self.depth();
        let mut exited = false;
        while self.factor_paths.last() == Some(&len) {
            self.factor_paths.pop();
            self.secondary.pop();
            exited = true;
        }
        exited
    }

    // Leave the next factor active whenever a caller can observe a stitch point.
    fn enter_factors(&mut self) {
        while self.is_path_end() {
            let index = self.secondary.len();
            let (payload, next) = self.enroll.clone()(
                self.enroll_payload.take().unwrap(), self.path(), index,
            );
            self.enroll_payload = Some(payload);
            let Some(next) = next else { break };
            self.factor_paths.push(self.depth());
            self.secondary.push(next);
        }
    }

    /// A combination between `ascend_until` and `ascend_until_branch`.
    /// if `allow_stop_on_val` is `true`, behaves as `ascend_until`
    fn ascend_cond(&mut self, allow_stop_on_val: bool) -> usize {
        let mut plen = self.depth();
        let mut ascended = 0;
        loop {
            if plen == 0 {
                return ascended;
            }
            while self.factor_paths.last() == Some(&plen) {
                self.factor_paths.pop();
                self.secondary.pop();
            }
            if let Some(idx) = self.factor_idx(false) {
                let zipper = &mut self.secondary[idx];
                let delta = if allow_stop_on_val {
                    zipper.ascend_until()
                } else {
                    zipper.ascend_until_branch()
                };
                plen -= delta;
                self.path.truncate(self.path.len() - delta);
                ascended += delta;
                if delta > 0 && (self.child_count() != 1 || (allow_stop_on_val && self.is_val())) {
                    return ascended;
                }
            } else {
                let delta = if allow_stop_on_val {
                    self.primary.ascend_until()
                } else {
                    self.primary.ascend_until_branch()
                };
                self.path.truncate(self.path.len() - delta);
                return ascended + delta;
            }
        }
    }

    /// a combination between `to_next_sibling` and `to_prev_sibling`
    fn to_sibling_byte(&mut self, next: bool) -> Option<u8> {
        if self.depth() == 0 { return None }
        let byte = self.focus_byte()?;
        let ascended = self.ascend(1);
        debug_assert_eq!(ascended, 1, "must ascend");
        let child_mask = self.child_mask();
        let Some(sibling_byte) = (if next {
            child_mask.next_bit(byte)
        } else {
            child_mask.prev_bit(byte)
        }) else {
            self.descend_to_existing_byte(byte);
            return None;
        };
        // SAFETY: The sibling came from the current focus's child mask.
        unsafe { self.descend_to_byte_unchecked(sibling_byte) };
        Some(sibling_byte)
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperAbsolutePath
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperAbsolutePath,
        SecondaryZ: ZipperMoving,
{
    fn origin_path(&self) -> &[u8] { &self.path }
    fn root_prefix_path(&self) -> &[u8] { &self.path[..self.root_len] }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperConcrete
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperConcrete,
        SecondaryZ: ZipperMoving + ZipperConcrete,
{
    fn shared_node_id(&self) -> Option<u64> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].shared_node_id()
        } else {
            self.primary.shared_node_id()
        }
    }
    fn is_shared(&self) -> bool {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].is_shared()
        } else {
            self.primary.is_shared()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperPathBuffer
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperPathBuffer,
        SecondaryZ: ZipperMoving + ZipperPathBuffer,
{
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] {
        assert!(len <= self.path.capacity());
        // SAFETY: The caller guarantees the requested bytes were initialized.
        unsafe { core::slice::from_raw_parts(self.path.as_ptr(), len) }
    }
    fn prepare_buffers(&mut self) {
        self.primary.prepare_buffers();
    }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) {
        self.path.reserve(path_len.saturating_sub(self.path.len()));
        self.primary.reserve_buffers(0, stack_depth);
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperValues<V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
        SecondaryZ: ZipperMoving + ZipperValues<V>,
{
    fn val(&self) -> Option<&V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val()
        } else {
            self.primary.val()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperValuesAt<V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValuesAt<V>,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperValuesAt<V>,
{
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val_at(path)
        } else {
            self.primary.val_at(path)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyValues<'trie, V>,
{
    fn get_val(&self) -> Option<&'trie V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val()
        } else {
            self.primary.get_val()
        }
    }
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'trie V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val_at(path)
        } else {
            self.primary.get_val_at(path)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyConditionalValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyConditionalValues<'trie, V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyConditionalValues<'trie, V>,
{
    type WitnessT = (PrimaryZ::WitnessT, Vec<SecondaryZ::WitnessT>);
    fn witness<'w>(&self) -> Self::WitnessT {
        let primary_witness = self.primary.witness();
        let secondary_witnesses = self.secondary.iter().map(|secondary| secondary.witness()).collect();
        (primary_witness, secondary_witnesses)
    }
    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V> where 'trie: 'w {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val_with_witness(&witness.1[idx])
        } else {
            self.primary.get_val_with_witness(&witness.0)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> Zipper for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + Zipper,
        SecondaryZ: ZipperMoving + Zipper,
{
    fn path_exists(&self) -> bool {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].path_exists()
        } else {
            self.primary.path_exists()
        }
    }
    fn is_val(&self) -> bool {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].is_val()
        } else {
            self.primary.is_val()
        }
    }
    fn child_count(&self) -> usize {
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_count()
        } else {
            self.primary.child_count()
        }
    }
    fn child_mask(&self) -> ByteMask {
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_mask()
        } else {
            self.primary.child_mask()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperMoving for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperMoving,
{
    #[inline]
    fn depth(&self) -> usize {
        self.path.len() - self.root_len
    }
    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.path.last().copied()
    }
    fn reset(&mut self) {
        self.factor_paths.clear();
        self.secondary.clear();
        self.primary.reset();
        self.path.truncate(self.root_len);
        self.enter_factors();
    }
    fn val_count(&self) -> usize {
        unimplemented!("method will probably get removed")
    }
    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, path: K) -> usize {
        let mut path = path.as_ref();
        let mut descended = 0;
        while !path.is_empty() {
            let good = if let Some(idx) = self.factor_idx(false) {
                self.secondary[idx].descend_to_existing(path)
            } else {
                self.primary.descend_to_existing(path)
            };
            if good == 0 {
                break;
            }
            self.path.extend_from_slice(&path[..good]);
            descended += good;
            path = &path[good..];
            self.enter_factors();
        }
        descended
    }
    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> {
        let mask = self.child_mask();
        let byte = mask.indexed_bit::<true>(child_idx)?;
        // SAFETY: The byte was selected from this focus's child mask.
        unsafe { self.descend_to_byte_unchecked(byte) };
        Some(byte)
    }
    #[inline]
    fn descend_first_byte(&mut self) -> Option<u8> {
        self.descend_indexed_byte(0)
    }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let mut moved = false;
        while self.child_count() == 1 {
            let advanced = if let Some(idx) = self.factor_idx(false) {
                let zipper = &mut self.secondary[idx];
                zipper.descend_until_observed(&mut (&mut self.path, &mut *obs))
            } else {
                self.primary.descend_until_observed(&mut (&mut self.path, &mut *obs))
            };
            if !advanced {
                break;
            }
            moved = true;
            self.enter_factors();
            if self.is_val() {
                break
            }
        }
        moved
    }
    #[inline]
    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte(true)
    }
    #[inline]
    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte(false)
    }
    fn ascend(&mut self, steps: usize) -> usize {
        let mut remaining = steps.min(self.depth());
        let steps = remaining;
        while remaining > 0 {
            self.exit_factors();
            if let Some(idx) = self.factor_idx(false) {
                let len = self.depth() - self.factor_paths[idx];
                let delta = len.min(remaining);
                self.secondary[idx].ascend(delta);
                self.path.truncate(self.path.len() - delta);
                remaining -= delta;
            } else {
                let ascended = self.primary.ascend(remaining);
                self.path.truncate(self.path.len() - ascended);
                return (steps - remaining) + ascended;
            }
        }
        steps
    }
    #[inline]
    fn ascend_byte(&mut self) -> bool {
        self.ascend(1) == 1
    }
    #[inline]
    fn ascend_until(&mut self) -> usize {
        self.ascend_cond(true)
    }
    #[inline]
    fn ascend_until_branch(&mut self) -> usize {
        self.ascend_cond(false)
    }
    fn descend_to_existing_byte(&mut self, k: u8) -> bool {
        let descended = if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].descend_to_existing_byte(k)
        } else {
            self.primary.descend_to_existing_byte(k)
        };
        if descended {
            self.path.push(k);
            self.enter_factors();
        }
        descended
    }

    #[inline]
    unsafe fn descend_to_byte_unchecked(&mut self, k: u8) {
        // SAFETY: The active factor supplied this focus's child mask.
        unsafe {
            if let Some(idx) = self.factor_idx(false) {
                self.secondary[idx].descend_to_byte_unchecked(k);
            } else {
                self.primary.descend_to_byte_unchecked(k);
            }
        }
        self.path.push(k);
        self.enter_factors();
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperPath for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperMoving,
{
    #[inline]
    fn path(&self) -> &[u8] {
        &self.path[self.root_len..]
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperIteration
for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        //The `enroll` closure receives the path traversed so far, which comes from the primary
        PrimaryZ: ZipperIteration + ZipperPath,
        SecondaryZ: ZipperIteration,
{ } //Use the default impl for all methods

impl<'trie, PrimaryZ, SecondaryZ, V: Clone + Send + Sync + Unpin, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperSubtries<V, GlobalAlloc> for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
        SecondaryZ: ZipperMoving + ZipperValues<V>,
{
    fn native_subtries(&self) -> bool { false }
    fn try_make_map(&self) -> Option<PathMap<V, GlobalAlloc>> { None }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, GlobalAlloc>> { None }
    fn alloc(&self) -> GlobalAlloc { global_alloc() }
}

#[cfg(test)]
mod tests {
    use crate::zipper::*;
    use crate::PathMap;

    #[test]
    fn exact_misses_preserve_stitched_children_through_wrappers() {
        let primary = PathMap::single(b"", 0u64);
        let suffix = PathMap::single(b"xyz", 1u64);
        let last = PathMap::single(b"!", 2u64);
        let product = || DependentProductZipperG::new_enroll(primary.read_zipper(), (), |(), _, index| {
            let next = match index {
                0 => Some(suffix.read_zipper()),
                1 => Some(last.read_zipper()),
                _ => None,
            };
            ((), next)
        });

        fn check(z: &mut impl ZipperIteration) {
            for _ in 0..2 {
                let mask = z.child_mask();
                assert_eq!(mask.iter().collect::<Vec<_>>(), [b'x']);
                for missing in [b"a".as_slice(), b"xyq", b"xyz?"] {
                    assert!(!z.try_descend_to(missing));
                    assert!(z.at_root());
                    assert_eq!(z.child_mask(), mask);
                }
                assert!(!z.descend_to_existing_byte(b'y'));
                assert_eq!(z.child_mask(), mask);
                assert!(z.to_next_val());
                assert!(z.to_next_val());
                assert!(!z.to_next_val());
                assert_eq!(z.child_mask(), mask);
                z.reset();
            }
        }

        check(&mut product());
        check(&mut PrefixZipper::new(b"p".as_slice(), product()).with_origin(b"p").unwrap());
        check(&mut PathTracker::new(product()));
        check(&mut Floating::new(product()));

        let mut prefixed = PrefixZipper::new(b"pre/".as_slice(), product());
        assert!(!prefixed.try_descend_to(b"pre/xyz?"));
        assert_eq!(prefixed.path(), b"");
        assert_eq!(prefixed.child_mask().iter().collect::<Vec<_>>(), [b'p']);
        assert!(prefixed.try_descend_to(b"pre/xyz!"));
        assert_eq!(prefixed.val(), Some(&2));
    }

    #[test]
    fn dep_test_1() {
        let mut btm = PathMap::new();
        let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        rs.iter().enumerate().for_each(|(i, r)| { btm.set_val_at(r.as_bytes(), i); });

        let mut dpz = DependentProductZipperG::new_enroll(btm.into_read_zipper_at_root(), (), |_, _, c| {
            if c == 0 { ((), Some(PathMap::single(".postfix", 0).into_read_zipper_at_root())) } else { ((), None) }
        });

        let mut full = String::new();
        let mut observed = Vec::<u8>::new();
        while dpz.to_next_val_observed(&mut observed) {
            assert_eq!(&observed[..], dpz.path());
            if dpz.child_count() == 0 {
                full.push_str(std::str::from_utf8(dpz.path()).unwrap());
                full.push('\n');
            }
        }
        assert_eq!(full, "arrow.postfix
bow.postfix
cannon.postfix
rom'i.postfix
romane.postfix
romanus.postfix
romulus.postfix
rubens.postfix
ruber.postfix
rubicon.postfix
rubicundus.postfix
")
    }

    #[test]
    fn dep_test_2() {
        let mut btm = PathMap::new();
        let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        rs.iter().enumerate().for_each(|(i, r)| { btm.set_val_at(r.as_bytes(), i); });

        let mut dpz = DependentProductZipperG::new_enroll(btm.into_read_zipper_at_root(), (),  |_, p, c| {
            if c == 0 { ((), Some(PathMap::single(p, 0).into_read_zipper_at_root())) } else { ((), None) }
        });

        let mut full = String::new();
        let mut observed = Vec::<u8>::new();
        while dpz.to_next_val_observed(&mut observed) {
            assert_eq!(&observed[..], dpz.path());
            if dpz.child_count() == 0 {
                full.push_str(std::str::from_utf8(dpz.path()).unwrap());
                full.push('\n');
            }
        }
        assert_eq!(full, "arrowarrow
bowbow
cannoncannon
rom'irom'i
romaneromane
romanusromanus
romulusromulus
rubensrubens
ruberruber
rubiconrubicon
rubicundusrubicundus
")
    }
}
