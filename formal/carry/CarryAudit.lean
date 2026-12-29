import CarryRigidity
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Carry

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let thms := [
    ``Carry.inside, ``Carry.reindex, ``Carry.sq_zero_iff, ``Carry.doubling_zero,
    ``Carry.energy_zero_iff, ``Carry.decompose, ``Carry.decompose_two,
    ``Carry.Readings.source, ``Carry.pull_system, ``Carry.energy_eq, ``Carry.transfer,
    ``Carry.Reference.white, ``Carry.Reference.system, ``Carry.Reference.balanced,
    ``Carry.recover, ``Carry.destination, ``Carry.recover_carry, ``Carry.named_rigidity]
  for decl in thms do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
  Lean.logInfo m!"Audited {thms.length} declarations"

namespace Sample

/- Four copies of the same two-letter β word. -/
private def X := [0,1,2,3,4,5,6,7]
private def a (i : Nat) := (i+1) % 8
private def b (i : Nat) := (i+4) % 8
private def make (k : Nat → Int) (i : Nat) : Row :=
  let prev : Int := ↑((i+7) % 8)
  let x : Int := ↑i
  ⟨x, 2, -x-2, k i*prev-x, 2-prev+k i*(-x-2), if i < 4 then 0 else 8, k i⟩

private def row := make (fun _ => 2)
private def mixed := make (fun i => if i = 0 then 2 else 1)
private def ones := make (fun _ => 1)

private theorem ref : Reference X a b row 4 := by
  constructor
  · decide
  · decide
  case separate =>
    intro i _ j _ eq _
    exact Int.ofNat_inj.mp eq
  case cycles => exact Or.inl (fun _ _ => ⟨0, rfl⟩)
  all_goals
    simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
               implies_true, and_true]
    decide

example : energy X a row = 0 := by decide

/- One marked target, and then no marked target on a single cycle. -/
private theorem mixedRef : Reference X a b mixed 4 := by
  constructor
  · decide
  · decide
  case separate =>
    intro i _ j _ eq _
    exact Int.ofNat_inj.mp eq
  case cycles =>
    have hit : ∀ i ∈ X, (mixed (a (walk a (7-i) i))).k = 2 := by
      simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
                 implies_true, and_true]
      decide
    exact Or.inl (fun i hi => ⟨7-i, hit i hi⟩)
  all_goals
    simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
               implies_true, and_true]
    decide

private theorem onesRef : Reference X a b ones 4 := by
  constructor
  · decide
  · decide
  case separate =>
    intro i _ j _ eq _
    exact Int.ofNat_inj.mp eq
  case cycles =>
    have hit : ∀ i ∈ X, walk a (8-i) i = 0 := by
      simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
                 implies_true, and_true]
      decide
    exact Or.inr ⟨0, fun i hi => ⟨8-i, hit i hi⟩⟩
  all_goals
    simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
               implies_true, and_true]
    decide

private def interchange (i : Nat) :=
  if i % 2 = 0 then i+1 else i-1

/- A nonidentity match in the first family, identity in the second. -/
example : Readings X a b row b (fun i => (row i).T) interchange id := by
  constructor
  · decide
  · decide
  · decide
  all_goals
    simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
               implies_true, and_true]
    decide

/- An alternative passes both tests if U,V are omitted, even though
   its carry at name 3 is different. -/
private def f (i : Nat) : Nat := [6,3,4,1,2,7,0,5][i]?.getD 0
private def r (i : Nat) : Nat := [0,1,2,5,6,7,4,3][i]?.getD 0
private def z (i : Nat) : Nat := [3,2,1,4,7,6,5,0][i]?.getD 0
private def alt (i : Nat) := (row (r i)).T

example : (X.map f).Perm X ∧ (X.map r).Perm X ∧ (X.map z).Perm X ∧
    ∀ i ∈ X, r (f i) = b (r i) ∧ z (a (f i)) = a (b (z i)) ∧
      (row (r i)).T = alt i ∧ (row (z i)).T = alt i := by
  simp only [X, List.forall_mem_cons, List.not_mem_nil, false_implies,
             implies_true, and_true]
  decide

example (r' z' : Nat → Nat) : ¬Readings X a b row f alt r' z' := by
  intro m
  exact (by decide : alt 3 ≠ (row 3).T) (recover_carry ref m 3 (by decide))

example (τ : Nat → Int) (r' z' : Nat → Nat) : ¬Readings X a b row f τ r' z' := by
  intro m
  exact (by decide : f 0 ≠ b 0) (named_rigidity ref m 0 (by decide))

example (τ : Nat → Int) (r' z' : Nat → Nat) : ¬Readings X a b mixed f τ r' z' := by
  intro m
  exact (by decide : f 0 ≠ b 0) (named_rigidity mixedRef m 0 (by decide))

example (τ : Nat → Int) (r' z' : Nat → Nat) : ¬Readings X a b ones f τ r' z' := by
  intro m
  exact (by decide : f 0 ≠ b 0) (named_rigidity onesRef m 0 (by decide))

end Sample
