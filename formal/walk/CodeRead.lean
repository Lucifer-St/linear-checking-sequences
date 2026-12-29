import LayerReplay

/- A physical code layout and a local parser proof for a fixed input segment.
   Every field of Layout concerns the reference machine. -/
namespace OpenWalk

variable {ι J U V : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {L : Layers M ι J}

abbrev zeros (n : Nat) := List.replicate n false

def Machine.after (M : Machine U) (i : U) : List Bool → U
  | [] => i
  | b :: w => M.after (M.step i b) w

theorem Machine.after_append (M : Machine U) (i : U) (a b : List Bool) :
    M.after i (a ++ b) = M.after (M.after i a) b := by
  induction a generalizing i with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Machine.after_zeros (M : Machine U) (i : U) (n : Nat) :
    M.after i (zeros n) = path M.zero i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [zeros, List.replicate_succ, Machine.after, Nat.add_comm, path_add]
    exact ih _

theorem Machine.out_length (M : Machine U) (i : U) (w : List Bool) :
    (M.out i w).length = w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

theorem Machine.out_append (M : Machine U) (i : U) (a b : List Bool) :
    M.out i (a ++ b) = M.out i a ++ M.out (M.after i a) b := by
  induction a generalizing i with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) (ih _)

theorem split_out {i : U} {y : V} {a b : List Bool}
    (e : N.out y (a ++ b) = M.out i (a ++ b)) :
    N.out y a = M.out i a ∧ N.out (N.after y a) b = M.out (M.after i a) b := by
  rw [Machine.out_append, Machine.out_append] at e
  exact List.append_inj e (by rw [Machine.out_length, Machine.out_length])

theorem ZeroIso.zeros_out (z : ZeroIso M N q) (i : U) (n : Nat) :
    N.out (q i) (zeros n) = M.out i (zeros n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [zeros, List.replicate_succ, Machine.out, Machine.out]
    rw [List.cons.injEq]
    exact ⟨z.emit i, (congrArg (fun y => N.out y (zeros n)) (z.next i)).trans (ih (M.zero i))⟩

private theorem out_prefix (M : Machine U) (u : U) {a b : Nat} (le : a ≤ b) :
    List.IsPrefix (M.out u (zeros a)) (M.out u (zeros b)) := by
  refine ⟨M.out (M.after u (zeros a)) (zeros (b-a)), ?_⟩
  rw [← Machine.out_append]
  simp only [zeros, List.replicate_append_replicate, Nat.add_sub_of_le le]

/-- A block starts immediately after its code. Its spacer runs up to
    the next code. Equal code strings may occur at different entries. -/
structure Layout (L : Layers M ι J) where
  start : ι → U
  offset : J → Nat
  code : ι → List Bool
  gap : ι → Nat
  marker : List Bool
  front : ∀ i ∈ L.names, List.IsPrefix marker (code i)
  only : ∀ u, M.out u (zeros marker.length) = marker → ∃ i ∈ L.names, u = L.entry i
  free : ∀ i ∈ L.names, ∀ k ∈ L.names, List.IsPrefix (code i) (code k) → code i = code k
  info : ∀ i ∈ L.names, ∀ k ∈ L.names, code i = code k →
    ink L.p i = ink L.p k ∧ gap i = gap k
  bits : ∀ i ∈ L.names, M.out (L.entry i) (zeros (code i).length) = code i
  endCode : ∀ i ∈ L.names, path M.zero (L.entry i) (code i).length = start i
  endGap : ∀ i ∈ L.names, path M.zero (start i) (gap i) = L.entry (L.α i)
  source : ∀ j i, i ∈ L.names → path M.zero (start i) (offset j) = L.cell j i

variable (D : Layout L) {i k : ι} {y : V}

/-- The two codes read at an actual code start are comparable even
    when the prescribed length and actual code length initially differ. -/
theorem Layout.same_code (hi : i ∈ L.names) (hk : k ∈ L.names)
    (e : M.out (L.entry k) (zeros (D.code i).length) = D.code i) :
    D.code k = D.code i := by
  rcases Nat.le_total (D.code k).length (D.code i).length with h | h
  · apply D.free k hk i hi
    have p := out_prefix M (L.entry k) h
    rw [D.bits k hk, e] at p
    exact p
  · apply Eq.symm
    apply D.free i hi k hk
    have p := out_prefix M (L.entry k) h
    rw [D.bits k hk, e] at p
    exact p

/-- Only the marker is used to force a code start. Prefix freedom then
    identifies the whole code, without asserting a unique block name. -/
theorem Layout.land (z : ZeroIso M N q) (hi : i ∈ L.names)
    (e : N.out y (zeros (D.code i).length) = D.code i) :
    ∃ k ∈ L.names, y = q (L.entry k) ∧ D.code k = D.code i := by
  obtain ⟨u, rfl⟩ := z.onto y
  rw [z.zeros_out] at e
  have h := out_prefix M u (D.front i hi).length_le
  rw [e] at h
  have len : (M.out u (zeros D.marker.length)).length = D.marker.length := by
    rw [Machine.out_length, zeros, List.length_replicate]
  have hit := (List.prefix_of_prefix_length_le h (D.front i hi) (Nat.le_of_eq len)).eq_of_length len
  obtain ⟨k, hk, rfl⟩ := D.only u hit
  exact ⟨k, hk, rfl, D.same_code hi hk e⟩

def Layers.extra (L : Layers M ι J) (long : Bool) : ι → ι :=
  if long then L.α else id

theorem Layers.extra_mem (L : Layers M ι J) (long : Bool) (hi : i ∈ L.names) :
    L.extra long i ∈ L.names := by
  cases long with
  | false => exact hi
  | true => exact L.sys.alpha.subset (List.mem_map_of_mem hi)

theorem Layers.beta_mem (L : Layers M ι J) (hi : i ∈ L.names) : L.β i ∈ L.names :=
  L.sys.beta.subset (List.mem_map_of_mem hi)

def Layout.tail (long : Bool) (i : ι) : List Bool :=
  zeros (D.code i).length ++
    (if long then zeros (D.gap i) ++ zeros (D.code (L.α i)).length else [])

def Layout.segment (j : J) (long : Bool) (i : ι) : List Bool :=
  zeros (D.offset j) ++ true :: D.tail long (L.β i)

/-- In the extended case the first code fixes the skip. The physical
    successor code can then be read at its own actual entry. -/
theorem Layout.read_tail (z : ZeroIso M N q) (long : Bool) (hi : i ∈ L.names)
    (e : N.out y (D.tail long i) = M.out (L.entry i) (D.tail long i)) :
    ∃ k ∈ L.names, y = q (L.entry k) ∧
      N.after y (D.tail long i) = q (D.start (L.extra long k)) ∧
      ink L.p (L.extra long k) = ink L.p (L.extra long i) := by
  unfold tail at e ⊢
  obtain ⟨first, rest⟩ := split_out e
  rw [D.bits i hi] at first
  obtain ⟨k, hk, rfl, code⟩ := D.land z hi first
  obtain ⟨label, skip⟩ := D.info k hk i hi code
  have one : N.after (q (L.entry k)) (zeros (D.code i).length) = q (D.start k) := by
    rw [Machine.after_zeros, z.path, ← code, D.endCode k hk]
  refine ⟨k, hk, rfl, ?_⟩
  rw [Machine.after_append, one]
  cases long with
  | false => exact ⟨rfl, label⟩
  | true =>
    rw [one, Machine.after_zeros, D.endCode i hi] at rest
    simp only [ite_true] at rest ⊢
    have next := (split_out rest).2
    have jump : N.after (q (D.start k)) (zeros (D.gap i)) = q (L.entry (L.α k)) := by
      rw [Machine.after_zeros, z.path, ← skip, D.endGap k hk]
    have ai : L.α i ∈ L.names := L.extra_mem true hi
    have ak : L.α k ∈ L.names := L.extra_mem true hk
    rw [jump, z.zeros_out, Machine.after_zeros, D.endGap i hi, D.bits _ ai] at next
    have code' := D.same_code ai ak next
    refine ⟨?_, (D.info _ ak _ ai code').1⟩
    rw [Machine.after_append, jump, Machine.after_zeros, z.path, ← code', D.endCode _ ak]
    rfl

/-- This lemma allows any incoming state y, including a misaligned
    state at the beginning of the first segment of a test. -/
theorem Layout.read_segment (z : ZeroIso M N q) (j : J) (long : Bool) (hi : i ∈ L.names)
    (e : N.out y (D.segment j long i) = M.out (D.start i) (D.segment j long i)) :
    ∃ k ∈ L.names,
      N.step (N.after y (zeros (D.offset j))) true = q (L.entry k) ∧
      N.after y (D.segment j long i) = q (D.start (L.extra long k)) ∧
      ink L.p (L.extra long k) = ink L.p (L.extra long (L.β i)) := by
  unfold segment at e ⊢
  have rest := (split_out e).2
  rw [Machine.after_zeros M, D.source j i hi, Machine.out, Machine.out,
      L.intended j i hi] at rest
  rw [Machine.after_append, Machine.after]
  exact D.read_tail z long (L.beta_mem hi) (List.cons.inj rest).2

theorem Layout.advance (j : J) (long : Bool) (hi : i ∈ L.names) :
    M.after (D.start i) (D.segment j long i) = D.start (L.extra long (L.β i)) := by
  have bi := L.beta_mem hi
  unfold segment tail
  rw [Machine.after_append, Machine.after_zeros, D.source j i hi, Machine.after,
    L.intended j i hi, Machine.after_append, Machine.after_zeros, D.endCode _ bi]
  cases long with
  | false => rfl
  | true =>
    simp only [ite_true]
    have ai : L.α (L.β i) ∈ L.names := L.extra_mem true bi
    rw [Machine.after_append, Machine.after_zeros M (D.start _), D.endGap _ bi,
      Machine.after_zeros, D.endCode _ ai]
    rfl

end OpenWalk
