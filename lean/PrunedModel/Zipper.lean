import PrunedModel.Map

/-!
# The zipper, over a trie with no dangling paths

Same cursor as `PathMapModel.Zip` — a trie, the absolute path the zipper was
created at, and the relative path to the focus — and the same read API.  What
changes is what the observations *mean*:

* `path_exists` is now "some value lies at or below here", because that is the
  only way to exist.
* `child_mask` is read off the keys rather than off a separate set of locations.
* `descend_until`, `ascend_until_branch`, `to_next_step` and the `k`-path
  primitives walk the prefix closure of the keys, which is the whole trie.

Everything else is a transcription of `PathMapModel.Zipper`, and deliberately so:
the point of the second model is a different *representation* of the same
contract, not a different reading of it.  Where the two models disagree, one of
them is wrong, and the fuzzer says which.

## The write zipper is rooted at the map root

`PrunedModel`'s fuzzer only ever builds a write zipper at the map root; see
`Fuzz.header`.  A write zipper rooted below it holds a node at its own root,
which survives as a dangling path once everything below it is removed, and
`prune_path` is documented not to rise above the zipper's origin.  That is a
location that exists without leading to a value, so it is outside this model by
construction rather than by a bug.  Off-root *writing* is still covered — the
root-rooted zipper reaches it with `descend_to`.
-/

namespace PrunedModel

open PathMapModel

/-- A zipper: a trie, the absolute path of the zipper's root, and the relative
path to the focus. -/
structure PZip (V : Type) where
  trie : PrunedMap V
  root : Path
  path : Path
deriving Repr

namespace PZip

variable {V : Type} (z : PZip V)

/-- `ZipperAbsolutePath::origin_path`: the absolute path of the focus. -/
def focus : Path := z.root ++ z.path

/-- `ZipperAbsolutePath::root_prefix_path`. -/
def rootPrefixPath : Path := z.root

/-- All locations of the zipper's subtrie, relative to its root, in depth-first
order.  The zipper's entire visible universe. -/
def subPaths : List Path :=
  if z.trie.pathExists z.root then z.trie.paths.filterMap (Path.stripPrefix z.root) else [[]]

/-! ## `trait Zipper` -/

/-- `Zipper::path_exists`. -/
def pathExists : Bool := z.trie.pathExists z.focus

/-- `Zipper::is_val`. -/
def isVal : Bool := (z.trie.valAt z.focus).isSome

/-- `Zipper::child_mask`. -/
def childMask : ByteMask := z.trie.childMask z.focus

/-- `Zipper::child_count`. -/
def childCount : Nat := z.childMask.length

/-- `ZipperMoving::focus_byte`: the byte last descended to reach the focus.
**Unspecified at the root**; the harness masks it there. -/
def focusByte : Option UInt8 := z.path.getLast?

/-! ## `trait ZipperValues` -/

/-- `ZipperValues::val`. -/
def val : Option V := z.trie.valAt z.focus

/-- `ZipperValues::val_at`: the value at `k`, relative to the focus. -/
def valAt (k : Path) : Option V := z.trie.valAt (z.focus ++ k)

/-! ## `trait ZipperSubtries` -/

/-- `ZipperInfallibleSubtries::make_map`.  Under the default `graft_root_vals`
feature the value at the focus becomes the new map's root value. -/
def makeMap : PrunedMap V := z.trie.subtrie z.focus

/-- The node below the focus — what `get_focus` returns.  This, not `makeMap`,
is what the algebraic operations and `graft_internal` consume. -/
def focusNode : PrunedMap V := (z.makeMap.removeVal []).2

/-- `get_focus().is_none()`: the focus has no descendants. -/
def focusNodeIsEmpty : Bool := z.trie.belowIsEmpty z.focus

/-! ## `trait ZipperMoving` — position -/

/-- The same zipper with its focus at the relative path `q`, so that an ancestor
or descendant can be named and then asked about. -/
def atPath (q : Path) : PZip V := { z with path := q }

/-- `ZipperMoving::at_root`. -/
def atRoot : Bool := z.path.isEmpty

/-- `ZipperMoving::reset`. -/
def reset : PZip V := { z with path := [] }

/-- `ZipperMoving::val_count`: values at and below the focus. -/
def valCount : Nat := z.trie.valCount z.focus

/-! ## `trait ZipperMoving` — descent -/

/-- `ZipperMoving::descend_to`.  Never fails; the focus may end up off-trie. -/
def descendTo (k : Path) : PZip V := { z with path := z.path ++ k }

/-- `ZipperMoving::descend_to_byte`. -/
def descendToByte (b : UInt8) : PZip V := z.descendTo [b]

/-- `ZipperMoving::descend_to_check`: descend, then report existence. -/
def descendToCheck (k : Path) : Bool × PZip V :=
  let z' := z.descendTo k
  (z'.pathExists, z')

/-- Descend by the full path on a hit, preserving the starting focus on a miss. -/
def tryDescendTo (k : Path) : Bool × PZip V :=
  let next := z.descendTo k
  if next.pathExists then (true, next) else (false, z)

/-- `ZipperMoving::descend_to_existing`: descend byte by byte, stopping where the
path stops existing.  Returns the number of bytes actually descended. -/
def descendToExisting (k : Path) : Nat × PZip V :=
  -- Existence is prefix-closed, so the prefixes of `k` that still exist form an
  -- initial segment: the answer is the longest prefix of `k` that exists.
  let reach := ((List.range (k.length + 1)).filter
    (fun j => (z.descendTo (k.take j)).pathExists)).getLast?.getD 0
  (reach, z.descendTo (k.take reach))

/-- `ZipperMoving::descend_to_val`: descend byte by byte, stopping at the first
value encountered *below* the starting focus, or where the path stops existing. -/
def descendToVal (k : Path) : Nat × PZip V :=
  let reach := ((List.range (k.length + 1)).filter
    (fun j => (z.descendTo (k.take j)).pathExists)).getLast?.getD 0
  let stop := ((List.range (reach + 1)).filter
    (fun j => 0 < j && (z.descendTo (k.take j)).isVal)).head?.getD reach
  (stop, z.descendTo (k.take stop))

/-- `ZipperMoving::descend_to_existing_byte`. -/
def descendToExistingByte (b : UInt8) : Bool × PZip V :=
  let z' := z.descendToByte b
  if z'.pathExists then (true, z') else (false, z)

/-- `ZipperMoving::descend_indexed_byte`: descend into the `idx`-th child in
ascending byte order, returning the byte moved to. -/
def descendIndexedByte (idx : Nat) : Option UInt8 × PZip V :=
  match z.childMask.indexedBit idx with
  | some b => (some b, z.descendToByte b)
  | none => (none, z)

/-- `ZipperMoving::descend_first_byte`. -/
def descendFirstByte : Option UInt8 × PZip V := z.descendIndexedByte 0

/-- `ZipperMoving::descend_last_byte`. -/
def descendLastByte : Option UInt8 × PZip V :=
  let c := z.childCount
  if c == 0 then (none, z) else z.descendIndexedByte (c - 1)

/-- `ZipperMoving::descend_until`: descend while there is exactly one child,
stopping on a value.  A no-op on a branch, a leaf, or a non-existent path.

The destination is the *nearest* descendant that carries a value or is not
single-childed; `subPaths` is in depth-first order, which along a chain is order
of increasing depth, so `find?` returns it. -/
def descendUntil : Bool × PZip V :=
  if z.childCount != 1 then (false, z)
  else
    match (z.subPaths.filter (fun q => z.path ≼ q && Path.lt z.path q)).find?
      (fun q => (z.atPath q).isVal || (z.atPath q).childCount != 1) with
    | some q => (true, z.atPath q)
    | none => (false, z)

/-- `ZipperMoving::descend_until_observed`: `descend_until`, reporting each byte
it descends.  For the `Vec<u8>` observer the reported sequence must be exactly
the path delta — the only way a blind zipper learns where it ended up. -/
def descendUntilObserved : Bool × Path × PZip V :=
  let (moved, z2) := z.descendUntil
  (moved, z2.path.drop z.path.length, z2)

/-- `ZipperMoving::descend_until_max_bytes`: `descend_until`, then ascend back to
at most `maxBytes` below the starting depth. -/
def descendUntilMaxBytes (maxBytes : Nat) : Bool × PZip V :=
  if maxBytes == 0 then (false, z)
  else
    let target := z.path.length + maxBytes
    let (moved, z') := z.descendUntil
    if z'.path.length > target then (moved, { z' with path := z'.path.take target })
    else (moved, z')

/-! ## `trait ZipperMoving` — ascent -/

/-- `ZipperMoving::ascend`: ascend `steps` bytes, clamping at the zipper root.
Returns the number of bytes actually ascended. -/
def ascend (steps : Nat) : Nat × PZip V :=
  let n := min steps z.path.length
  (n, { z with path := z.path.take (z.path.length - n) })

/-- `ZipperMoving::ascend_byte`: `ascend(1) == 1`. -/
def ascendByte : Bool × PZip V :=
  let (n, z2) := z.ascend 1
  (n == 1, z2)

/-- `ZipperMoving::ascend_until`: ascend to the nearest strict ancestor that
carries a value or branches, or to the root.  Returns the bytes ascended.

`properPrefixes` is shortest-first, so the last qualifying element is the
deepest; the root always qualifies, so there is always an answer. -/
def ascendUntil : Nat × PZip V :=
  if z.atRoot then (0, z)
  else
    let stops := (Path.properPrefixes z.path).filter fun a =>
      a.isEmpty || (z.atPath a).isVal || (z.atPath a).childCount > 1
    let a := (stops.getLast?).getD []
    (z.path.length - a.length, z.atPath a)

/-- `ZipperMoving::ascend_until_branch`: as above, but values do not stop it. -/
def ascendUntilBranch : Nat × PZip V :=
  if z.atRoot then (0, z)
  else
    let stops := (Path.properPrefixes z.path).filter fun a =>
      a.isEmpty || (z.atPath a).childCount > 1
    let a := (stops.getLast?).getD []
    (z.path.length - a.length, z.atPath a)

/-! ## `trait ZipperMoving` — lateral movement -/

/-- `ZipperMoving::to_next_sibling_byte`.

At the zipper root there is no last byte, so the documented answer — and the
`ZipperMoving` default implementation's — is "did not move".  The native
`ReadZipper` instead consults the last byte of the *absolute* origin path and
can leave its own root (FINDINGS.md #3); the fuzzer skips the operation at the
root so that known bug does not mask others. -/
def toNextSiblingByte : Option UInt8 × PZip V :=
  match z.focusByte with
  | none => (none, z)
  | some cur =>
      if z.atRoot then (none, z)
      else
        let up := (z.ascendByte).2
        match up.childMask.nextBit cur with
        | some b => (some b, up.descendToByte b)
        | none => (none, z)

/-- `ZipperMoving::to_prev_sibling_byte`. -/
def toPrevSiblingByte : Option UInt8 × PZip V :=
  match z.focusByte with
  | none => (none, z)
  | some cur =>
      if z.atRoot then (none, z)
      else
        let up := (z.ascendByte).2
        match up.childMask.prevBit cur with
        | some b => (some b, up.descendToByte b)
        | none => (none, z)

/-- `ZipperMoving::move_to_path`: jump to `p` relative to the zipper root.
Returns the number of bytes shared with the old location. -/
def moveToPath (p : Path) : Nat × PZip V :=
  let overlap := ((List.range (min p.length z.path.length)).takeWhile
    (fun i => p[i]? == z.path[i]?)).length
  (overlap, { z with path := p })

/-- Move to the longest existing prefix, reporting the overlap with the old path.
This operation starts at an existing focus. -/
def moveToExistingPath (p : Path) : Nat × PZip V :=
  ((z.moveToPath p).1, (z.reset.descendToExisting p).2)

/-! ## `trait ZipperMoving` — depth-first stepping -/

/-- `ZipperMoving::to_next_step`: the next existing location in depth-first
order.  On exhaustion the focus returns to the root and the result is `false`. -/
def toNextStep : Bool × PZip V :=
  match z.subPaths.find? (fun q => Path.lt z.path q) with
  | some q => (true, { z with path := q })
  | none => (false, z.reset)

/-! ## `trait ZipperIteration` -/

/-- `ZipperIteration::to_next_val`: the next location carrying a value, in
depth-first order.  Never reports the value at the starting focus. -/
def toNextVal : Bool × PZip V :=
  match z.subPaths.find?
    (fun q => Path.lt z.path q && (z.trie.valAt (z.root ++ q)).isSome) with
  | some q => (true, { z with path := q })
  | none => (false, z.reset)

/-- `ZipperReadOnlyIteration::to_next_get_val`. -/
def toNextGetVal : Option V × PZip V :=
  let (moved, z') := z.toNextVal
  (if moved then z'.val else none, z')

/-- `ZipperIteration::descend_last_path`: follow the last child to the end of
the depth-first-greatest path below the focus. -/
def descendLastPath : Bool × PZip V :=
  let cands := z.subPaths.filter (fun q => z.path ≼ q)
  match cands.getLast? with
  | some q => if q == z.path then (false, z) else (true, { z with path := q })
  | none => (false, z)

/-- The shared core of `descend_first_k_path` and `to_next_k_path`
(`k_path_internal`): the depth-first-least existing location exactly `k` bytes
below the common ancestor at depth `base`, strictly after the current focus.  On
failure the focus moves to that ancestor. -/
def kPathFrom (base k : Nat) : Bool × PZip V :=
  let anc := z.path.take base
  match z.subPaths.find?
    (fun q => q.length == base + k && anc ≼ q && Path.lt z.path q) with
  | some q => (true, { z with path := q })
  | none => (false, { z with path := anc })

/-- `ZipperIteration::descend_first_k_path`. -/
def descendFirstKPath (k : Nat) : Bool × PZip V := z.kPathFrom z.path.length k

/-- `ZipperIteration::to_next_k_path`: the next existing location at the same
depth, under the common ancestor `k` bytes above the focus.

When the focus is shallower than `k` the native `ReadZipper` falls back to the
**zipper root** as the common ancestor, so the call behaves like
`descend_first_k_path(k)` from the root and can succeed; the `ZipperIteration`
default returns `false` without moving.  The model follows the native one, which
is what the public API reaches. -/
def toNextKPath (k : Nat) : Bool × PZip V :=
  if k ≤ z.path.length then z.kPathFrom (z.path.length - k) k else z.kPathFrom 0 k

/-! ## `trait ZipperForking` -/

/-- `ZipperForking::fork_read_zipper`: a new zipper rooted at the current focus. -/
def forkReadZipper : PZip V := { z with root := z.focus, path := [] }

/-- A partial descent from an existing position reaches an existing position. -/
theorem descendToExisting_exists (k : Path) (h : z.pathExists = true) :
    (z.descendToExisting k).2.pathExists = true := by
  unfold descendToExisting
  let candidates := (List.range (k.length + 1)).filter
    (fun j => (z.descendTo (k.take j)).pathExists)
  change (z.descendTo (k.take (candidates.getLast?.getD 0))).pathExists = true
  cases e : candidates.getLast? with
  | none => simpa [e, descendTo] using h
  | some j =>
      have mem := List.mem_of_getLast? e
      have valid := (List.mem_filter.mp mem).2
      simpa [e] using valid

/-- A child-mask hit is exactly the condition for a checked byte to succeed. -/
theorem descendToByte_exists_of_mem_mask {b : UInt8} (hb : b ∈ z.childMask) :
    (z.descendToByte b).pathExists = true := by
  rw [childMask, PrunedMap.childMask, ByteMask.mem_ofList, List.mem_filterMap] at hb
  obtain ⟨q, hq, hbyte⟩ := hb
  split at hbyte
  · rename_i tail he
    replace hbyte := Option.some.inj hbyte
    subst b
    have hpath := Path.append_of_stripPrefix z.focus q _ he
    unfold pathExists PrunedMap.pathExists
    rw [Bool.or_eq_true]
    refine Or.inr (List.any_eq_true.mpr ⟨q, hq, ?_⟩)
    rw [Path.isPrefixOf_iff, hpath]
    simp [focus, descendToByte, descendTo, List.append_assoc]
  · contradiction

theorem checkedByte_eq_of_mem_mask {b : UInt8} (hb : b ∈ z.childMask) :
    z.descendToExistingByte b = (true, z.descendToByte b) := by
  simp [descendToExistingByte, z.descendToByte_exists_of_mem_mask hb]

theorem atPath_exists_of_mem_subPaths (hroot : z.reset.pathExists = true)
    {q : Path} (hq : q ∈ z.subPaths) : (z.atPath q).pathExists = true := by
  have h : z.trie.pathExists z.root = true := by simpa [reset, pathExists, focus] using hroot
  rw [subPaths, if_pos h] at hq
  obtain ⟨p, hp, hstrip⟩ := List.mem_filterMap.mp hq
  have he := Path.append_of_stripPrefix z.root p q hstrip
  simpa [atPath, pathExists, focus, ← he] using
    (PrunedMap.pathExists_iff_mem_paths z.trie p).mpr hp

theorem atPath_exists_of_prefix (h : z.pathExists = true) {p : Path}
    (hp : p <+: z.path) : (z.atPath p).pathExists = true := by
  apply z.trie.pathExists_of_prefix _ h
  obtain ⟨tail, he⟩ := hp
  exact ⟨tail, by simpa [atPath, focus, List.append_assoc] using congrArg (z.root ++ ·) he⟩

theorem reset_exists (h : z.pathExists = true) : z.reset.pathExists = true :=
  z.atPath_exists_of_prefix h List.nil_prefix

private theorem exists_of_find (hroot : z.reset.pathExists = true)
    {p : Path} {f pred : Path → Bool}
    (h : (z.subPaths.filter f).find? pred = some p) : (z.atPath p).pathExists = true :=
  z.atPath_exists_of_mem_subPaths hroot (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1

private theorem exists_of_last (hroot : z.reset.pathExists = true)
    {p : Path} {f : Path → Bool}
    (h : (z.subPaths.filter f).getLast? = some p) : (z.atPath p).pathExists = true :=
  z.atPath_exists_of_mem_subPaths hroot (List.mem_filter.mp (List.mem_of_getLast? h)).1

theorem kPathFrom_exists (base k : Nat) (h : z.pathExists = true) :
    (z.kPathFrom base k).2.pathExists = true := by
  unfold kPathFrom
  try dsimp only
  split
  · rename_i p hp
    exact z.atPath_exists_of_mem_subPaths (z.reset_exists h) (List.mem_of_find?_eq_some hp)
  · exact z.atPath_exists_of_prefix h (List.take_prefix _ _)

theorem descendFirstKPath_exists (k : Nat) (h : z.pathExists = true) :
    (z.descendFirstKPath k).2.pathExists = true :=
  z.kPathFrom_exists  _ _ h

theorem toNextKPath_exists (k : Nat) (h : z.pathExists = true) :
    (z.toNextKPath k).2.pathExists = true := by
  unfold toNextKPath
  split <;> exact z.kPathFrom_exists  _ _ h

theorem moveToExistingPath_exists (p : Path) (h : z.pathExists = true) :
    (z.moveToExistingPath p).2.pathExists = true :=
  z.reset.descendToExisting_exists p (z.reset_exists h)

theorem ascend_exists (steps : Nat) (h : z.pathExists = true) :
    (z.ascend steps).2.pathExists = true :=
  z.atPath_exists_of_prefix h (List.take_prefix _ _)

private theorem lastAncestor_exists (h : z.pathExists = true) (f : Path → Bool) :
    (z.atPath (((Path.properPrefixes z.path).filter f).getLast?.getD [])).pathExists = true := by
  cases he : ((Path.properPrefixes z.path).filter f).getLast? with
  | some p =>
    exact z.atPath_exists_of_prefix h
      (Path.prefix_of_mem_properPrefixes (List.mem_filter.mp (List.mem_of_getLast? he)).1)
  | none =>
    exact z.reset_exists h

theorem ascendUntil_exists (h : z.pathExists = true) : z.ascendUntil.2.pathExists = true := by
  unfold ascendUntil
  split
  · exact h
  · exact z.lastAncestor_exists h _

theorem ascendUntilBranch_exists (h : z.pathExists = true) :
    z.ascendUntilBranch.2.pathExists = true := by
  unfold ascendUntilBranch
  split
  · exact h
  · exact z.lastAncestor_exists h _

theorem descendIndexedByte_exists (i : Nat) (h : z.pathExists = true) :
    (z.descendIndexedByte i).2.pathExists = true := by
  unfold descendIndexedByte
  split
  · rename_i b hb
    exact z.descendToByte_exists_of_mem_mask (List.mem_of_getElem? hb)
  · exact h

theorem descendLastByte_exists (h : z.pathExists = true) :
    z.descendLastByte.2.pathExists = true := by
  unfold descendLastByte
  try dsimp only
  split
  · exact h
  · exact z.descendIndexedByte_exists _ h

theorem descendUntil_exists (h : z.pathExists = true) :
    z.descendUntil.2.pathExists = true := by
  unfold descendUntil
  split
  · exact h
  · split
    · rename_i p hp
      exact z.exists_of_find (z.reset_exists h) hp
    · exact h

private theorem descendUntil_trie : z.descendUntil.2.trie = z.trie := by
  unfold descendUntil
  repeat' first | rfl | split

theorem descendUntilMaxBytes_exists (n : Nat) (h : z.pathExists = true) :
    (z.descendUntilMaxBytes n).2.pathExists = true := by
  unfold descendUntilMaxBytes
  split
  · exact h
  · dsimp only
    split
    · exact z.descendUntil.2.atPath_exists_of_prefix

        (z.descendUntil_exists h) (List.take_prefix _ _)
    · exact z.descendUntil_exists h

theorem descendToVal_exists (k : Path) (h : z.pathExists = true) :
    (z.descendToVal k).2.pathExists = true := by
  let reach := (z.descendToExisting k).1
  let candidates := (List.range (reach + 1)).filter
    (fun j => 0 < j && (z.descendTo (k.take j)).isVal)
  let stop := candidates.head?.getD reach
  have hstop : stop ≤ reach := by
    cases he : candidates.head? with
    | some j =>
      have hj := List.mem_range.mp (List.mem_filter.mp (List.mem_of_head? he)).1
      simp only [stop, he, Option.getD_some]
      omega
    | none => simp [stop, he]
  have hp : k.take stop <+: k.take reach := by
    have htake := List.take_prefix stop (k.take reach)
    simpa [List.take_take, Nat.min_eq_left hstop] using htake
  exact (z.descendTo k |>.atPath (z.path ++ k.take reach)).atPath_exists_of_prefix
     (z.descendToExisting_exists k h)
    ((List.prefix_append_right_inj z.path).mpr hp)

theorem toNextSiblingByte_exists (h : z.pathExists = true) :
    z.toNextSiblingByte.2.pathExists = true := by
  unfold toNextSiblingByte
  split
  · exact h
  · split
    · exact h
    · dsimp only
      split
      · rename_i b hb
        exact z.ascendByte.2.descendToByte_exists_of_mem_mask (List.mem_filter.mp (List.mem_of_head? hb)).1
      · exact h

theorem toPrevSiblingByte_exists (h : z.pathExists = true) :
    z.toPrevSiblingByte.2.pathExists = true := by
  unfold toPrevSiblingByte
  split
  · exact h
  · split
    · exact h
    · dsimp only
      split
      · rename_i b hb
        exact z.ascendByte.2.descendToByte_exists_of_mem_mask (List.mem_filter.mp (List.mem_of_getLast? hb)).1
      · exact h

theorem toNextStep_exists (h : z.pathExists = true) :
    z.toNextStep.2.pathExists = true := by
  unfold toNextStep
  try dsimp only
  split
  · rename_i p hp
    exact z.atPath_exists_of_mem_subPaths (z.reset_exists h) (List.mem_of_find?_eq_some hp)
  · exact z.reset_exists h

theorem toNextVal_exists (h : z.pathExists = true) :
    z.toNextVal.2.pathExists = true := by
  unfold toNextVal
  try dsimp only
  split
  · rename_i p hp
    exact z.atPath_exists_of_mem_subPaths (z.reset_exists h) (List.mem_of_find?_eq_some hp)
  · exact z.reset_exists h

theorem descendLastPath_exists (h : z.pathExists = true) :
    z.descendLastPath.2.pathExists = true := by
  unfold descendLastPath
  try dsimp only
  split
  · rename_i p hp
    split
    · exact h
    · exact z.exists_of_last (z.reset_exists h) hp
  · exact h

/-- A read zipper with an existing focus. -/
def Grounded (V : Type) := { z : PZip V // z.pathExists = true }

namespace Grounded

variable {V : Type} (z : Grounded V)

/-- Open a grounded zipper only when the requested focus exists. -/
def openAt (zip : PZip V) : Option (Grounded V) :=
  if h : zip.pathExists = true then some ⟨zip, h⟩ else none

def tryDescendTo (p : Path) : Bool × Grounded V :=
  let next := z.val.descendTo p
  if h : next.pathExists = true then (true, ⟨next, h⟩) else (false, z)

def descendToExistingByte (b : UInt8) : Bool × Grounded V :=
  z.tryDescendTo [b]

def reset : Grounded V :=
  ⟨z.val.reset, z.val.reset_exists z.property⟩

def forkReadZipper : Grounded V :=
  ⟨{ z.val with root := z.val.focus, path := [] }, by
    simpa [PZip.pathExists, PZip.focus] using z.property⟩

def descendToByteUnchecked (b : UInt8) (hb : b ∈ z.val.childMask) : Grounded V :=
  ⟨z.val.descendToByte b, z.val.descendToByte_exists_of_mem_mask hb⟩

def descendIndexedByte (idx : Nat) : Option UInt8 × Grounded V :=
  match h : z.val.childMask.indexedBit idx with
  | some b => (some b, z.descendToByteUnchecked b (List.mem_of_getElem? h))
  | none => (none, z)

def descendFirstByte : Option UInt8 × Grounded V :=
  z.descendIndexedByte 0

def descendLastByte : Option UInt8 × Grounded V :=
  if z.val.childCount == 0 then (none, z) else z.descendIndexedByte (z.val.childCount - 1)

private def keep (result : α × PZip V) (h : result.2.pathExists = true) : α × Grounded V :=
  (result.1, ⟨result.2, h⟩)

def descendToExisting (p : Path) : Nat × Grounded V :=
  keep (z.val.descendToExisting p) (z.val.descendToExisting_exists p z.property)

def descendToVal (p : Path) : Nat × Grounded V :=
  keep (z.val.descendToVal p) (z.val.descendToVal_exists p z.property)

def moveToExistingPath (p : Path) : Nat × Grounded V :=
  keep (z.val.moveToExistingPath p) (z.val.moveToExistingPath_exists p z.property)

def ascend (steps : Nat) : Nat × Grounded V :=
  keep (z.val.ascend steps) (z.val.ascend_exists steps z.property)

def ascendUntil : Nat × Grounded V :=
  keep (z.val.ascendUntil) (z.val.ascendUntil_exists z.property)

def ascendUntilBranch : Nat × Grounded V :=
  keep (z.val.ascendUntilBranch) (z.val.ascendUntilBranch_exists z.property)

def descendUntil : Bool × Grounded V :=
  keep (z.val.descendUntil) (z.val.descendUntil_exists z.property)

def descendUntilMaxBytes (n : Nat) : Bool × Grounded V :=
  keep (z.val.descendUntilMaxBytes n) (z.val.descendUntilMaxBytes_exists n z.property)

def toNextSiblingByte : Option UInt8 × Grounded V :=
  keep (z.val.toNextSiblingByte) (z.val.toNextSiblingByte_exists z.property)

def toPrevSiblingByte : Option UInt8 × Grounded V :=
  keep (z.val.toPrevSiblingByte) (z.val.toPrevSiblingByte_exists z.property)

def toNextStep : Bool × Grounded V :=
  keep (z.val.toNextStep) (z.val.toNextStep_exists z.property)

def toNextVal : Bool × Grounded V :=
  keep (z.val.toNextVal) (z.val.toNextVal_exists z.property)

def descendLastPath : Bool × Grounded V :=
  keep (z.val.descendLastPath) (z.val.descendLastPath_exists z.property)

def descendFirstKPath (k : Nat) : Bool × Grounded V :=
  keep (z.val.descendFirstKPath k) (z.val.descendFirstKPath_exists k z.property)

def toNextKPath (k : Nat) : Bool × Grounded V :=
  keep (z.val.toNextKPath k) (z.val.toNextKPath_exists k z.property)

def ascendByte : Bool × Grounded V :=
  let (n, next) := z.ascend 1
  (n == 1, next)

def descendUntilObserved : Bool × Path × Grounded V :=
  let (moved, next) := z.descendUntil
  (moved, next.val.path.drop z.val.path.length, next)

def toNextGetVal : Option V × Grounded V :=
  let (moved, next) := z.toNextVal
  (if moved then next.val.val else none, next)

def kWalk (k : Nat) : List Path × Grounded V :=
  let (ok, first) := z.descendFirstKPath k
  if !ok then ([], first) else go 31 first [first.val.path]
where
  go : Nat → Grounded V → List Path → List Path × Grounded V
    | 0, current, acc => (acc.reverse, current)
    | n + 1, current, acc =>
        let (moved, next) := current.toNextKPath k
        if moved then go n next (next.val.path :: acc) else (acc.reverse, next)

end Grounded

private def groundedFixture : PZip UInt64 :=
  ⟨PrunedMap.mk' [([0, 0], 1), ([0, 1], 2), ([1], 3)], [], []⟩

#guard (Grounded.openAt groundedFixture).isSome
#guard (Grounded.openAt (groundedFixture.atPath [2])).isNone
#guard ((Grounded.openAt groundedFixture).map fun z =>
  match z.descendFirstKPath 2 with
  | (true, first) =>
    match first.toNextKPath 2 with
    | (true, second) =>
      let (moved, exhausted) := second.toNextKPath 2
      first.val.path == [0, 0] && second.val.path == [0, 1] &&
        !moved && exhausted.val.atRoot &&
        (z.descendToExistingByte 0).2.val.path == (z.val.descendToByte 0).path
    | _ => false
  | _ => false).getD false

end PZip
end PrunedModel
