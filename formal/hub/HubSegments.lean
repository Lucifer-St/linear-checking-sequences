import BitSchedule
import BlindHub

/- The unmodified OpenWalk code parser is used with an empty type of
   direct layers.  Each new layer has a variable prefix before the last 1.
   Its length is determined by the code of its source block. -/
namespace OpenWalk.Sparse

variable {ι U V : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {L : Layers M ι Empty} {D : Layout L} {d p j : Nat} {i k : ι} {y : V}

def Ordinary (d p j : Nat) : Prop := j < d ∧ j ≠ p ∧ j ≠ p+1

inductive Layer (d p : Nat) where
  | hub (bit : Fin 2)
  | ordinary (offset : Nat) (valid : Ordinary d p offset)

def distance (D : Layout L) (p : Nat) (i : ι) := D.gap i + p

/-- All fields concern the specification alone.  There are two hub layers.
    The ordinary choice is local to the source name and offset. -/
structure Scheme (D : Layout L) (d p : Nat) where
  room : 3 ≤ p
  hubs : p+1 < d
  size : ∀ i ∈ L.names, (D.code i).length = p
  width : ∀ i ∈ L.names, d ≤ distance D p i
  marks : Anchors M L.names D.start
  bit : Nat → ι → Fin 2
  fits : ∀ j, Ordinary d p j → ∀ i ∈ L.names, j + (bit j i).val < d
  jump : ∀ b : Fin 2, ∀ i ∈ L.names,
    M.step (path M.zero (D.start (L.α i)) (p + b.val)) true = L.entry (L.β i)
  localStep : ∀ j, Ordinary d p j → ∀ i ∈ L.names,
    M.step (path M.zero (D.start i) j) true =
      path M.zero (D.start i) (j + (bit j i).val)

def front (D : Layout L) (a : Layer d p) (i : ι) : List Bool :=
  match a with
  | .hub b => zeros (distance D p i + (p + b.val))
  | .ordinary j _ => zeros j ++ true :: zeros (distance D p i - j + p)

def segment (D : Layout L) (a : Layer d p) (long : Bool) (i : ι) :=
  front D a i ++ true :: D.tail long (L.β i)

def target (D : Layout L) (N : Machine V) (a : Layer d p) (i : ι) (y : V) :=
  N.step (N.after y (front D a i)) true

theorem front_eq (a : Layer d p) (hi : i ∈ L.names) (hk : k ∈ L.names)
    (code : D.code i = D.code k) : front D a i = front D a k := by
  have gap := (D.info _ hi _ hk code).2
  cases a <;> simp only [front, distance, gap]

namespace Scheme

variable (A : Scheme D d p)
include A

theorem next_start (hi : i ∈ L.names) :
    path M.zero (D.start i) (distance D p i) = D.start (L.α i) := by
  have ai : L.α i ∈ L.names := L.extra_mem true hi
  rw [distance, path_add, D.endGap i hi, ← A.size _ ai, D.endCode _ ai]

theorem intended (a : Layer d p) (hi : i ∈ L.names) :
    M.step (M.after (D.start i) (front D a i)) true = L.entry (L.β i) := by
  cases a with
  | hub b =>
    rw [front, Machine.after_zeros, path_add, A.next_start hi, A.jump b i hi]
  | ordinary j hj =>
    have fit := A.fits j hj i hi
    have width := A.width i hi
    have len : j + (A.bit j i).val + (distance D p i - j + p) =
        distance D p i + (p + (A.bit j i).val) := by omega
    rw [front, Machine.after_append, Machine.after_zeros, Machine.after, A.localStep j hj i hi,
      Machine.after_zeros, ← path_add, len, path_add, A.next_start hi, A.jump _ i hi]

theorem advance (a : Layer d p) (long : Bool) (hi : i ∈ L.names) :
    M.after (D.start i) (segment D a long i) = D.start (L.action long i) := by
  have bi := L.beta_mem hi
  rw [segment, Machine.after_append, Machine.after, A.intended a hi, Layout.tail,
    Machine.after_append, Machine.after_zeros, D.endCode _ bi]
  cases long with
  | false => rfl
  | true =>
    have ai : L.α (L.β i) ∈ L.names := L.extra_mem true bi
    simp only [ite_true]
    rw [Machine.after_append, Machine.after_zeros M (D.start _), D.endGap _ bi, Machine.after_zeros,
      D.endCode _ ai]
    rfl

end Scheme

/-- Equal final codes also carry the gap information for the next segment.
    In the extended test the first code fixes how far to skip. -/
theorem terminal_code (z : ZeroIso M N q) (long : Bool)
    (hi : i ∈ L.names) (hk : k ∈ L.names)
    (same : N.out (q (L.entry k)) (D.tail long i) = M.out (L.entry i) (D.tail long i)) :
    D.code (L.extra long k) = D.code (L.extra long i) := by
  unfold Layout.tail at same
  obtain ⟨first, rest⟩ := split_out same
  rw [z.zeros_out, D.bits i hi] at first
  have code := D.same_code hi hk first
  cases long with
  | false => exact code
  | true =>
    have skip := (D.info _ hk _ hi code).2
    have ai : L.α i ∈ L.names := L.extra_mem true hi
    have ak : L.α k ∈ L.names := L.extra_mem true hk
    have one : N.after (q (L.entry k)) (zeros (D.code i).length) = q (D.start k) := by
      rw [Machine.after_zeros, z.path, ← code, D.endCode k hk]
    rw [one, Machine.after_zeros, D.endCode i hi] at rest
    simp only [ite_true] at rest
    have next := (split_out rest).2
    have jump : N.after (q (D.start k)) (zeros (D.gap i)) = q (L.entry (L.α k)) := by
      rw [Machine.after_zeros, z.path, ← skip, D.endGap k hk]
    rw [jump, z.zeros_out, Machine.after_zeros, D.endGap i hi, D.bits _ ai] at next
    exact D.same_code ai ak next

/-- Even an entirely misaligned first segment reports a genuine endpoint.
    Only the suffix after its final 1 is needed in this lemma. -/
theorem Scheme.read (A : Scheme D d p) (z : ZeroIso M N q)
    (a : Layer d p) (long : Bool) (hi : i ∈ L.names)
    (same : N.out y (segment D a long i) = M.out (D.start i) (segment D a long i)) :
    ∃ k ∈ L.names, target D N a i y = q (L.entry k) ∧
      N.after y (segment D a long i) = q (D.start (L.extra long k)) ∧
      D.code (L.extra long k) = D.code (L.action long i) := by
  unfold segment at same ⊢
  have piece := (split_out same).2
  rw [Machine.out, Machine.out, A.intended a hi] at piece
  have tail := (List.cons.inj piece).2
  obtain ⟨k, hk, hit, done, _⟩ := D.read_tail z long (L.beta_mem hi) tail
  rw [Machine.after_append, Machine.after]
  refine ⟨k, hk, hit, done, ?_⟩
  rw [hit] at tail
  exact terminal_code z long (L.beta_mem hi) hk tail

/-- The attempt depends only on the putative named source and layer.
    The basic and extended attempts share the same function. -/
noncomputable def trial (D : Layout L) (N : Machine V) (q : U → V)
    (a : Layer d p) (i : ι) : Option ι := by
  classical
  exact if h : ∃ k ∈ L.names, target D N a i (q (D.start i)) = q (L.entry k)
        then some h.choose else none

theorem trial_eq (z : ZeroIso M N q) (a : Layer d p) :
    trial D N q a i = some k ↔
      k ∈ L.names ∧ target D N a i (q (D.start i)) = q (L.entry k) := by
  unfold trial
  split
  next h =>
    have spec := h.choose_spec
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact spec
    · intro hit
      exact congrArg some (L.entry_inj _ spec.1 _ hit.1
        (z.inj _ _ (spec.2.symm.trans hit.2)))
  next h =>
    exact ⟨fun e => (nomatch e), fun hit => (h ⟨k, hit⟩).elim⟩

end OpenWalk.Sparse
