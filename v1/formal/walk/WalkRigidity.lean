import OpenWalk
import NamedRigidity

/- From open endpoint records to the two independent conjugacies used
   by the integer rigidity argument. -/
namespace OpenWalk
open AffineEnergy AffineEnergy.Named

variable {ι C : Type} {p : ι → Black} {names : List ι} {ref alt α β : ι → ι}
  {trial : ι → Option ι} {P : Plan ι C} {r : Nat} {x : C → Nat → ι} {place : ι → ι}

abbrev ink (p : ι → Black) (i : ι) := (p i).color

/-- The schedule and endpoint sequence for each family can be chosen
    independently. Failure of a macro is represented by none. -/
def Observed (names : List ι) (p : ι → Black) (ref : ι → ι) (trial : ι → Option ι) : Prop :=
  ∃ (C : Type) (P : Plan ι C) (r : Nat) (x : C → Nat → ι),
    0 < r ∧ Covers P names ref ∧ Windows names ref (ink p) r ∧
    Record P ref (ink p) names trial (ink p) r x

private theorem stayed (perm : (names.map ref).Perm names) (i) (hi : i ∈ names) :
    ref i ∈ names :=
  perm.subset (List.mem_map_of_mem hi)

/-- Invert the placement to match the challenger-to-reference convention
    of Named.WordIso. Arbitrary completions outside names are harmless. -/
theorem Lock.wordIso
    (h : Lock P names ref (ink p) names trial (ink p) r x place)
    (perm : (names.map ref).Perm names)
    (ok : ∀ i ∈ names, trial i = some (alt i)) :
    (names.map alt).Perm names ∧ ∃ tag, WordIso names p ref alt tag := by
  classical
  have edge (i) (hi : i ∈ names) : alt (place i) = place (ref i) :=
    Option.some.inj ((ok _ (stayed h.visits i hi)).symm.trans (h.edge i hi))
  let tag i := if hi : i ∈ names then (h.surjective i hi).choose else i
  have inv (i) (hi : i ∈ names) : tag (place i) = i := by
    have mem := stayed h.visits i hi
    have spec := (h.surjective _ mem).choose_spec
    simp only [tag, dite_eq_left mem]
    exact h.injective _ spec.1 _ hi spec.2
  refine ⟨?_, tag, ?_, ?_, ?_⟩
  · have e : (names.map place).map alt = (names.map ref).map place := by
      simp only [List.map_map]
      exact List.map_congr_left edge
    exact (h.visits.symm.map alt).trans (e.symm ▸ (perm.map place).trans h.visits)
  · have e : (names.map place).map tag = names := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) inv).trans (List.map_id ..)
    exact (h.visits.symm.map tag).trans (by rw [e])
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := h.surjective i hi
    rw [inv j hj]
    exact (h.label j hj).symm
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := h.surjective i hi
    rw [inv j hj, edge j hj, inv _ (stayed perm j hj)]

/-- A matching record forces success on every name, a permutation of the
    names, and a color-preserving conjugacy. No challenger permutation,
    return to the representative, or cycle decomposition is assumed. -/
theorem Observed.wordIso (obs : Observed names p ref trial)
    (nd : names.Nodup) (perm : (names.map ref).Perm names) :
    ∃ alt, (∀ i ∈ names, trial i = some (alt i)) ∧
      (names.map alt).Perm names ∧ ∃ tag, WordIso names p ref alt tag := by
  obtain ⟨C, P, r, x, positive, cover, sep, data⟩ := obs
  obtain ⟨place, h⟩ := recover id nd (Nat.le_refl _) positive (stayed perm) cover sep data
  let alt i := (trial i).getD i
  have ok (i) (hi : i ∈ names) : trial i = some (alt i) := by
    obtain ⟨j, hj, rfl⟩ := h.surjective i hi
    simp only [alt, h.edge j hj, Option.getD_some]
  exact ⟨alt, ok, h.wordIso perm ok⟩

/-- The long test has the same partial first leg as the short test,
    followed by the known successor α. -/
theorem observed_rigidity (nd : names.Nodup) (sys : System names α β p)
    (zero : ZeroRows names α p) (sep : Separated names p)
    (short : Observed names p β trial)
    (long : Observed names p (α ∘ β) (fun i => (trial i).map α)) :
    ∀ i ∈ names, trial i = some (β i) := by
  have perm : (names.map (α ∘ β)).Perm names := by
    rw [← List.map_map]
    exact (sys.beta.map α).trans sys.alpha
  obtain ⟨alt, ok, altperm, b, hb⟩ := short.wordIso nd sys.beta
  obtain ⟨other, ok', _, c, hc⟩ := long.wordIso nd perm
  have longIso : WordIso names p (α ∘ β) (α ∘ alt) c := by
    refine ⟨hc.visits, hc.color, ?_⟩
    intro i hi
    have e : (α ∘ alt) i = other i := by
      have he := ok' i hi
      rw [ok i hi] at he
      exact Option.some.inj he
    rw [e]
    exact hc.next i hi
  intro i hi
  rw [ok i hi, named_rigidity sys zero sep altperm hb longIso i hi]

end OpenWalk
