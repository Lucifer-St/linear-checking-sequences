import MatchingRecovery

/-! A concrete test for the hypotheses, including unused cells and an
exit that enters the paired block directly. -/

namespace MatchingSwitch.Example

deriving instance DecidableEq for State

/-- The active vertex in each block loops on 0 and leaves on 1.
At the unused vertex, even the two output functions disagree. -/
def trial : Trial Unit Bool Bool Bool where
  table := {
    root := .outside ()
    next := fun q a => match q, a with
      | .outside _, _ => .block false false
      | .block b v, false => .block b v
      | .block false _, true => .block true false
      | .block true _, true => .outside ()
    output := fun q a => match q with
      | .block b true => b
      | _ => a
  }
  input := fun t => decide (t = 2 ∨ t = 4)
  length := 5

def swap : Switch Bool Bool where
  mate := Bool.not
  back := by decide
  distinct := by decide
  bit := fun _ v _ => !v
  shared := by decide

theorem support (b v a : Bool) : trial.Used b v a ↔ v = false := by
  constructor
  · rintro ⟨i, hi, qi, _⟩
    have active : ∀ t : Fin 5, ∀ c w : Bool, trial.path t = .block c w → w = false := by
      decide
    exact active ⟨i, hi⟩ b v qi
  · rintro rfl
    have all : ∀ c x : Bool, ∃ t : Fin 5, trial.path t = .block c false ∧ trial.input t = x := by
      decide
    obtain ⟨t, ht⟩ := all b a
    exact ⟨t, t.isLt, ht⟩

theorem compatible : Compatible trial swap := by
  constructor
  · intro b v a hv
    exact (support _ _ _).mpr ((support _ _ _).mp hv)
  · intro b v a hv
    have eq := (support _ _ _).mp hv
    subst v
    rfl
  · intro b v a _ w
    cases a <;> cases b <;> simp [trial, swap]

theorem visits : EvenVisits trial swap := by
  intro b s d h
  obtain ⟨⟨enter, inside⟩, bound, leave⟩ := h
  change s + d < 5 at bound
  have active (t : Nat) (lo : s ≤ t) (hi : t ≤ s+d) :
      trial.path t = .block b false := by
    obtain ⟨v, q⟩ := inside t lo hi
    have used : trial.Used b v (trial.input t) := ⟨t, Nat.lt_of_le_of_lt hi bound, q, rfl⟩
    exact ((support _ _ _).mp used) ▸ q
  have check : ∀ c : Bool, ∀ i n : Fin 5, i.val + n.val < 5 →
      (i.val = 0 ∨ trial.path (i.val-1) ≠ .block c false) →
      trial.path i.val = .block c false → trial.path (i.val+n.val) = .block c false →
      trial.path (i.val+n.val+1) ≠ .block c false →
      trial.parity swap i.val (n.val+1) = false := by decide
  exact check b ⟨s, by omega⟩ ⟨d, by omega⟩ bound
    (enter.imp_right fun hprev eq => hprev ⟨false, eq⟩)
    (active s (Nat.le_refl _) (Nat.le_add_right _ _))
    (active (s+d) (Nat.le_add_right _ _) (Nat.le_refl _))
    (fun eq => leave ⟨false, eq⟩)

theorem admissible : Admissible trial swap := by
  refine ⟨compatible, visits, ?_, ?_⟩
  · rintro b ⟨v, hv⟩
    change State.outside () = State.block b v at hv
    contradiction
  · rintro b ⟨z, hz⟩
    have hloop := (hz false false ((support _ _ _).mpr rfl)).1 false rfl
    change true = (z false ^^ z false) at hloop
    simp at hloop

/-- The collision of sources at 2 and 3 is exactly at the join between
the visits. The switched graph cannot map back to the original. -/
theorem adjacent_join :
    trial.path 2 = .block false false ∧ trial.path 3 = .block true false ∧
    (trial.switched swap).path 2 = (trial.switched swap).path 3 ∧
    (∀ t, t < trial.length → (trial.switched swap).emit t = trial.emit t) ∧
    ¬ ∃ f, Hom (trial.switched swap).table trial.table f := by
  exact ⟨rfl, rfl, rfl, same_output compatible visits, no_hom_to_original admissible false⟩

end MatchingSwitch.Example
