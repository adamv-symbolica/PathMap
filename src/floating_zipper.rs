use crate::PathMap;
use crate::alloc::{Allocator, GlobalAlloc, global_alloc};
use crate::trie_node::AbstractNodeRef;
use crate::utils::ByteMask;
use crate::zipper::*;

/// Adds movement through missing paths to a zipper that stays on existing paths.
///
/// After a descent leaves the trie, the source stays at the last existing prefix.
/// Ascending past the missing suffix resumes traversal of the source.
#[derive(Debug)]
pub struct Floating<Z, A: Allocator = GlobalAlloc> {
    alloc: A,
    inner: Option<Z>,
    path: Vec<u8>,
    root_len: usize,
    excess: usize,
}

impl<Z: ZipperAbsolutePath + Clone, A: Allocator> Clone for Floating<Z, A> {
    fn clone(&self) -> Self {
        let inner = self.inner.as_ref().map(|inner| {
            let mut cloned = inner.clone();
            cloned.move_to_existing_path(inner.path());
            cloned
        });
        Self {
            alloc: self.alloc.clone(),
            inner,
            path: self.path.clone(),
            root_len: self.root_len,
            excess: self.excess,
        }
    }
}

impl<Z: ZipperAbsolutePath> Floating<Z> {
    /// Wraps a zipper at its current focus, keeping its original root.
    ///
    /// Panics if the source is currently on a missing path.
    pub fn new(inner: Z) -> Self {
        Self::new_in(inner, global_alloc())
    }

    /// Wraps a reader at the requested root, retaining the root bytes if it is missing.
    pub fn from_at_path(path: impl AsRef<[u8]>, reader: Option<Z>) -> Self {
        Self::from_at_path_in(path, reader, global_alloc())
    }
}

impl<Z: ZipperMoving> Floating<Z> {
    /// Resets the source to its root and tracks paths relative to that root.
    ///
    /// Works with sources that do not track their own paths.
    pub fn from_root(inner: Z) -> Self {
        Self::from_root_in(inner, global_alloc())
    }
}

impl<Z> Floating<Z> {
    /// Creates a zipper rooted at a missing absolute path.
    pub fn missing(path: impl AsRef<[u8]>) -> Self {
        Self::missing_in(path, global_alloc())
    }
}

impl<Z: ZipperAbsolutePath, A: Allocator> Floating<Z, A> {
    /// Wraps a zipper at its existing focus, using `alloc` for missing subtrees.
    pub fn new_in(inner: Z, alloc: A) -> Self {
        assert!(inner.path_exists(), "Floating requires an existing source focus");
        let path = inner.origin_path().to_vec();
        let root_len = inner.root_prefix_path().len();
        Self { alloc, inner: Some(inner), path, root_len, excess: 0 }
    }

    /// Wraps a reader or creates a missing root, using `alloc` for missing subtrees.
    pub fn from_at_path_in(path: impl AsRef<[u8]>, reader: Option<Z>, alloc: A) -> Self {
        match reader {
            Some(reader) => Self::new_in(reader, alloc),
            None => Self::missing_in(path, alloc),
        }
    }
}

impl<Z: ZipperMoving, A: Allocator> Floating<Z, A> {
    /// Resets to the source's existing root and tracks relative paths.
    pub fn from_root_in(mut inner: Z, alloc: A) -> Self {
        inner.reset();
        assert!(inner.path_exists(), "Floating requires an existing source root");
        Self { alloc, inner: Some(inner), path: Vec::new(), root_len: 0, excess: 0 }
    }
}

impl<Z, A: Allocator> Floating<Z, A> {
    /// Creates a zipper rooted at a missing absolute path with the given allocator.
    pub fn missing_in(path: impl AsRef<[u8]>, alloc: A) -> Self {
        let path = path.as_ref().to_vec();
        Self { alloc, root_len: path.len(), path, inner: None, excess: 0 }
    }

    /// Returns the source only when it is at the same focus as this zipper.
    pub fn source_at_focus(&self) -> Option<&Z> {
        if self.excess == 0 { self.inner.as_ref() } else { None }
    }

    fn source_at_focus_mut(&mut self) -> Option<&mut Z> {
        if self.excess == 0 { self.inner.as_mut() } else { None }
    }

    /// Forks a read zipper at the current focus if it exists.
    pub fn fork_read_zipper<V>(&self) -> Option<Z::ReadZipperT<'_>>
    where Z: ZipperForking<V> {
        self.source_at_focus().map(ZipperForking::fork_read_zipper)
    }
}

impl<Z: Zipper, A: Allocator> Zipper for Floating<Z, A> {
    fn path_exists(&self) -> bool { self.source_at_focus().is_some() }

    fn is_val(&self) -> bool { self.source_at_focus().is_some_and(Zipper::is_val) }

    fn child_count(&self) -> usize { self.source_at_focus().map_or(0, Zipper::child_count) }

    fn child_mask(&self) -> ByteMask {
        self.source_at_focus().map_or(ByteMask::EMPTY, Zipper::child_mask)
    }
}

impl<Z: ZipperMoving, A: Allocator> Floating<Z, A> {
    fn to_sibling(&mut self, next: bool) -> Option<u8> {
        if self.at_root() {
            return None;
        }
        let byte = self.focus_byte()?;
        self.ascend_byte();
        let mask = self.child_mask();
        let sibling = if next { mask.next_bit(byte) } else { mask.prev_bit(byte) };
        self.descend_to_byte(sibling.unwrap_or(byte));
        sibling
    }

    fn ascend_to_stop(&mut self, stop_at_value: bool) -> usize {
        let excess = self.excess;
        self.path.truncate(self.path.len() - excess);
        self.excess = 0;
        if self.at_root() || (excess > 0 &&
            (self.child_count() > 1 || (stop_at_value && self.is_val()))) {
            return excess;
        }
        let Some(inner) = self.inner.as_mut() else { return excess };
        let ascended = if stop_at_value { inner.ascend_until() } else { inner.ascend_until_branch() };
        self.path.truncate(self.path.len() - ascended);
        excess + ascended
    }
}

impl<Z: ZipperMoving, A: Allocator> ZipperMoving for Floating<Z, A> {
    fn depth(&self) -> usize { self.path.len() - self.root_len }

    fn focus_byte(&self) -> Option<u8> { self.path.last().copied() }

    fn reset(&mut self) {
        if let Some(inner) = self.inner.as_mut() {
            inner.reset();
        }
        self.excess = 0;
        self.path.truncate(self.root_len);
    }

    fn val_count(&self) -> usize { self.source_at_focus().map_or(0, ZipperMoving::val_count) }


    fn try_descend_to<K: AsRef<[u8]>>(&mut self, path: K) -> bool {
        let path = path.as_ref();
        if !self.source_at_focus_mut().is_some_and(|inner| inner.try_descend_to(path)) {
            return false;
        }
        self.path.extend_from_slice(path);
        true
    }

    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, k: K) -> usize {
        let path = k.as_ref();
        let descended = self.source_at_focus_mut().map_or(0, |inner| inner.descend_to_existing(path));
        self.path.extend_from_slice(&path[..descended]);
        descended
    }

    fn descend_to_existing_byte(&mut self, k: u8) -> bool {
        if self.source_at_focus_mut().is_some_and(|inner| inner.descend_to_existing_byte(k)) {
            self.path.push(k);
            true
        } else {
            false
        }
    }

    fn ascend(&mut self, steps: usize) -> usize {
        let steps = steps.min(self.depth());
        let missing = steps.min(self.excess);
        self.excess -= missing;
        let existing = self.inner.as_mut().map_or(0, |inner| inner.ascend(steps - missing));
        let ascended = missing + existing;
        self.path.truncate(self.path.len() - ascended);
        ascended
    }

    fn ascend_until(&mut self) -> usize { self.ascend_to_stop(true) }

    fn ascend_until_branch(&mut self) -> usize { self.ascend_to_stop(false) }

    fn to_next_sibling_byte(&mut self) -> Option<u8> { self.to_sibling(true) }

    fn to_prev_sibling_byte(&mut self) -> Option<u8> { self.to_sibling(false) }
}

impl<Z: ZipperMoving, A: Allocator> ZipperFloating for Floating<Z, A> {
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) {
        let path = k.as_ref();
        let descended = self.source_at_focus_mut().map_or(0, |inner| inner.descend_to_existing(path));
        self.excess += path.len() - descended;
        self.path.extend_from_slice(path);
    }
}

impl<Z: ZipperMoving, A: Allocator> ZipperPath for Floating<Z, A> {
    fn path(&self) -> &[u8] { &self.path[self.root_len..] }
}

impl<Z: ZipperMoving, A: Allocator> ZipperAbsolutePath for Floating<Z, A> {
    fn origin_path(&self) -> &[u8] { &self.path }

    fn root_prefix_path(&self) -> &[u8] { &self.path[..self.root_len] }
}

impl<Z: ZipperMoving, A: Allocator> ZipperIteration for Floating<Z, A> {}

impl<V, Z: ZipperValues<V>, A: Allocator> ZipperValues<V> for Floating<Z, A> {
    fn val(&self) -> Option<&V> { self.source_at_focus()?.val() }
}

impl<V, Z: ZipperValuesAt<V>, A: Allocator> ZipperValuesAt<V> for Floating<Z, A> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        self.source_at_focus()?.val_at(path)
    }
}

impl<'a, V: Clone + Send + Sync, Z: ZipperReadOnlyValues<'a, V>, A: Allocator> ZipperReadOnlyValues<'a, V> for Floating<Z, A> {
    fn get_val(&self) -> Option<&'a V> { self.source_at_focus()?.get_val() }

    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'a V> {
        self.source_at_focus()?.get_val_at(path)
    }
}

impl<'a, V, Z, A: Allocator> ZipperReadOnlyConditionalValues<'a, V> for Floating<Z, A>
where Z: ZipperReadOnlyConditionalValues<'a, V>,
{
    type WitnessT = Option<Z::WitnessT>;

    fn witness(&self) -> Self::WitnessT {
        self.inner.as_ref().map(ZipperReadOnlyConditionalValues::witness)
    }

    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V>
    where 'a: 'w {
        self.source_at_focus()?.get_val_with_witness(witness.as_ref()?)
    }
}

impl<'a, V, Z, A: Allocator> ZipperReadOnlyConditionalIteration<'a, V> for Floating<Z, A>
where Z: ZipperMoving + ZipperReadOnlyConditionalValues<'a, V>,
{}

impl<Z: ZipperConcrete, A: Allocator> ZipperConcrete for Floating<Z, A> {
    fn shared_node_id(&self) -> Option<u64> { self.source_at_focus()?.shared_node_id() }

    fn is_shared(&self) -> bool { self.source_at_focus().is_some_and(ZipperConcrete::is_shared) }
}

impl<'a, V, Z, A: Allocator> ZipperReadOnlyIteration<'a, V> for Floating<Z, A>
where
    V: Clone + Send + Sync,
    Z: ZipperMoving + ZipperReadOnlyValues<'a, V>,
{}

impl<V, Z, A: Allocator> ZipperSubtries<V, A> for Floating<Z, A>
where
    V: Clone + Send + Sync + Unpin,
    Z: ZipperSubtries<V, A>,
{
    fn native_subtries(&self) -> bool {
        self.source_at_focus().is_none_or(ZipperSubtries::native_subtries)
    }

    fn try_make_map(&self) -> Option<PathMap<V, A>> {
        match self.source_at_focus() {
            Some(source) => source.try_make_map(),
            None => Some(PathMap::new_in(self.alloc.clone())),
        }
    }

    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> {
        match self.source_at_focus() {
            Some(source) => source.trie_ref(),
            None => Some(TrieRefBorrowed::new_invalid_in(self.alloc.clone()).into()),
        }
    }

    fn alloc(&self) -> A {
        self.source_at_focus().map_or_else(|| self.alloc.clone(), ZipperSubtries::alloc)
    }
}

impl<V, Z, A: Allocator> ZipperInfallibleSubtries<V, A> for Floating<Z, A>
where
    V: Clone + Send + Sync + Unpin,
    Z: ZipperInfallibleSubtries<V, A>,
{
    fn make_map(&self) -> PathMap<V, A> {
        self.source_at_focus().map_or_else(|| PathMap::new_in(self.alloc.clone()), ZipperInfallibleSubtries::make_map)
    }

    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        self.source_at_focus().map_or_else(
            || TrieRefBorrowed::new_invalid_in(self.alloc.clone()).into(),
            ZipperInfallibleSubtries::get_trie_ref,
        )
    }

    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        self.source_at_focus().map_or(
            OpaqueAbstractNodeRef(AbstractNodeRef::None),
            ZipperInfallibleSubtries::get_focus,
        )
    }

    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        self.source_at_focus().map_or(OpaqueAbstractNodeRef(AbstractNodeRef::None), |z| z.get_focus_at(path))
    }

    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        self.source_at_focus()?.try_borrow_focus()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PathMap;

    #[test]
    fn wraps_overlay_and_pathless_readers() {
        let a = PathMap::single(b"left/x", 1);
        let b = PathMap::single(b"right/y", 2);
        let overlay = || OverlayZipper::new(
            a.read_zipper_at_path(b"left/").unwrap(),
            b.read_zipper_at_path(b"right/").unwrap(),
        );
        let mut grounded = overlay();
        assert!(grounded.try_descend_to(b"x"));
        let mut z = Floating::new(grounded);
        assert_eq!(z.origin_path(), b"x");
        z.descend_to(b"z");
        assert!(!z.path_exists());
        assert_eq!(z.ascend(1), 1);
        assert_eq!(z.val(), Some(&1));

        let mut z = Floating::from_root(ZipperFollower::new(overlay()));
        z.descend_to(b"yz");
        assert_eq!(z.path(), b"yz");
        assert!(z.ascend_byte());
        assert_eq!(z.val(), Some(&2));
    }

    #[cfg(feature = "nightly")]
    #[test]
    fn custom_allocator_is_used_for_missing_subtrees() {
        use std::alloc::System;

        let mut map = PathMap::new_in(System);
        map.set_val_at(b"ab", 1u64);
        let mut z = Floating::new_in(map.read_zipper(), System);
        assert_eq!(z.make_map().val_at(b"ab"), Some(&1));
        z.descend_to(b"ax");
        let empty: PathMap<u64, System> = z.make_map();
        assert!(empty.is_empty());
        assert!(!z.get_trie_ref().path_exists());

        let missing = Floating::from_at_path_in(b"x", map.read_zipper_at_path(b"x"), System);
        let empty: PathMap<u64, System> = missing.make_map();
        assert!(empty.is_empty());
    }

    #[test]
    fn reenters_at_existing_ancestor_and_preserves_absolute_root() {
        let map = PathMap::from_iter([(b"root/left", 1), (b"root/wide", 2)]);
        let mut z = Floating::new(map.read_zipper_at_borrowed_path(b"root/").unwrap());
        z.descend_to(b"missing");
        assert!(!z.path_exists());
        assert_eq!(z.origin_path(), b"root/missing");
        assert_eq!(z.move_to_existing_path(b"misses"), 0);
        assert!(z.path_exists());
        assert_eq!(z.root_prefix_path(), b"root/");
        assert!(z.try_descend_to(b"wide"));
        assert_eq!(z.val(), Some(&2));
    }

    #[test]
    fn missing_root_retains_its_absolute_path() {
        let mut z = Floating::<EmptyZipper>::missing(b"missing");
        z.descend_to(b"/child");
        assert_eq!(z.path(), b"/child");
        assert_eq!(z.origin_path(), b"missing/child");
        assert!(!z.to_next_val());
        assert_eq!(z.origin_path(), b"missing");
        assert!(!z.path_exists());
    }

    #[test]
    fn graft_from_missing_root_respects_graft_root_vals() {
        let source = PathMap::<u64>::new();
        let missing = Floating::from_at_path(b"absent", source.read_zipper_at_path(b"absent"));
        let mut target = PathMap::from_iter([(b"dest".as_slice(), 1), (b"dest/child", 2)]);
        target.write_zipper_at_path(b"dest").graft(&missing);

        assert_eq!(target.val_at(b"dest/child"), None);
        let expected = if cfg!(feature = "graft_root_vals") { None } else { Some(&1) };
        assert_eq!(target.val_at(b"dest"), expected);
    }

    #[test]
    fn failed_checked_descent_restores_borrowed_root_and_iteration() {
        let map = PathMap::from_iter([(b"root/ab", 1), (b"root/ac", 2)]);
        let mut z = map.read_zipper_at_borrowed_path(b"root/").unwrap();
        assert!(!z.try_descend_to(b"ad"));
        assert_eq!(z.origin_path(), b"root/");
        assert_eq!(z.depth(), 0);
        assert!(z.to_next_val());
        assert_eq!(z.val(), Some(&1));
        assert!(!z.try_descend_to(b"x"));
        assert!(z.to_next_val());
        assert_eq!(z.val(), Some(&2));
    }

    #[test]
    fn failed_checked_descent_discards_staged_frames() {
        let first = vec![b'a'; 180];
        let mut second = first.clone();
        second[145] = b'b';
        let map = PathMap::from_iter([(&first, 1), (&second, 2)]);
        let mut z = map.read_zipper_at_borrowed_path(&first[..3]).unwrap();

        let mut missing = first[3..].to_vec();
        missing[160] = b'c';
        assert!(!z.try_descend_to(&missing));
        assert_eq!(z.origin_path(), &first[..3]);
        assert!(z.to_next_val());
        assert_eq!(z.val(), Some(&1));
        assert!(z.to_next_val());
        assert_eq!(z.val(), Some(&2));

        z.reset();
        assert!(z.try_descend_to(&second[3..145]));
        assert_eq!(z.child_count(), 2);
    }

}

/// A count-only cursor used when another zipper supplies all path bytes.
#[derive(Clone)]
pub(crate) struct ZipperFollower<Z> {
    pub(crate) inner: Z,
    lag: usize,
}

impl<Z> ZipperFollower<Z> {
    pub(crate) fn new(inner: Z) -> Self {
        Self { inner, lag: 0 }
    }

    pub(crate) fn at_focus(&self) -> Option<&Z> {
        (self.lag == 0).then_some(&self.inner)
    }
}

impl<Z: Zipper> Zipper for ZipperFollower<Z> {
    fn path_exists(&self) -> bool { self.at_focus().is_some_and(Zipper::path_exists) }
    fn is_val(&self) -> bool { self.at_focus().is_some_and(Zipper::is_val) }
    fn child_count(&self) -> usize { self.at_focus().map_or(0, Zipper::child_count) }
    fn child_mask(&self) -> ByteMask { self.at_focus().map_or(ByteMask::EMPTY, Zipper::child_mask) }
}

impl<Z: ZipperMoving> ZipperMoving for ZipperFollower<Z> {
    fn depth(&self) -> usize { self.inner.depth() + self.lag }

    fn focus_byte(&self) -> Option<u8> { self.at_focus()?.focus_byte() }

    fn reset(&mut self) {
        self.lag = 0;
        self.inner.reset();
    }

    fn val_count(&self) -> usize { self.at_focus().map_or(0, ZipperMoving::val_count) }

    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, k: K) -> usize {
        if self.lag == 0 { self.inner.descend_to_existing(k) } else { 0 }
    }

    fn descend_to_existing_byte(&mut self, k: u8) -> bool {
        self.lag == 0 && self.inner.descend_to_existing_byte(k)
    }

    #[inline]
    unsafe fn descend_to_byte_unchecked(&mut self, k: u8) {
        debug_assert_eq!(self.lag, 0);
        // SAFETY: At zero lag, the child mask comes from the inner zipper.
        unsafe { self.inner.descend_to_byte_unchecked(k) };
    }

    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        self.lag == 0 && self.inner.descend_until_observed(obs)
    }

    fn descend_until_max_bytes_observed<Obs: PathObserver>(&mut self, limit: usize, obs: &mut Obs) -> bool {
        self.lag == 0 && self.inner.descend_until_max_bytes_observed(limit, obs)
    }

    fn ascend(&mut self, steps: usize) -> usize {
        let lag = steps.min(self.lag);
        self.lag -= lag;
        lag + self.inner.ascend(steps - lag)
    }

    fn ascend_until(&mut self) -> usize {
        let lag = core::mem::take(&mut self.lag);
        if lag > 0 && (self.is_val() || self.child_count() > 1) {
            lag
        } else {
            lag + self.inner.ascend_until()
        }
    }

    fn ascend_until_branch(&mut self) -> usize {
        let lag = core::mem::take(&mut self.lag);
        if lag > 0 && self.child_count() > 1 {
            lag
        } else {
            lag + self.inner.ascend_until_branch()
        }
    }
}

impl<Z: ZipperMoving> ZipperFloating for ZipperFollower<Z> {
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) {
        let path = k.as_ref();
        self.lag += path.len() - self.descend_to_existing(path);
    }

    fn descend_to_byte(&mut self, k: u8) {
        if !self.descend_to_existing_byte(k) {
            self.lag += 1;
        }
    }
}

impl<V, Z: ZipperValues<V>> ZipperValues<V> for ZipperFollower<Z> {
    fn val(&self) -> Option<&V> { self.at_focus()?.val() }
}

impl<V, Z: ZipperValuesAt<V>> ZipperValuesAt<V> for ZipperFollower<Z> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        self.at_focus()?.val_at(path)
    }
}

impl<Z: ZipperConcrete> ZipperConcrete for ZipperFollower<Z> {
    fn shared_node_id(&self) -> Option<u64> { self.at_focus()?.shared_node_id() }
    fn is_shared(&self) -> bool { self.at_focus().is_some_and(ZipperConcrete::is_shared) }
}
