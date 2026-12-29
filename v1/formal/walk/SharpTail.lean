import OpenWalk

/- One fewer observation can lose the closing edge for EVERY r ≥ 1.
   Positions 0,...,r form a cycle, with the only marker at r-1. The
   challenger stays at r instead of going back to 0. -/
namespace OpenWalk.SharpTail

def turn (r i : Nat) := (i+1) % (r+1)
def mark (r i : Nat) : Bool := decide (i+1 = r)
def stuck (r i : Nat) : Option Nat := some (min (i+1) r)
def plan (r : Nat) : Plan Nat Unit := ⟨fun _ => 0, fun _ => r+1⟩
def samples (r : Nat) (_ : Unit) (t : Nat) := min t r

variable {r i j : Nat}

private theorem walk (hi : i ≤ r) (u : Nat) :
    path (turn r) i u = (i+u) % (r+1) := by
  induction u with
  | zero => exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)).symm
  | succ u ih => simp only [path, turn, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem pos (r t : Nat) : (plan r).pos (turn r) () t = t % (r+1) := by
  simpa only [Plan.pos, plan, Nat.zero_add] using walk (Nat.zero_le r) t

private theorem earlier (hi : i < r) (hj : j ≤ r)
    (e : ∀ u < r, mark r (path (turn r) i u) = mark r (path (turn r) j u)) :
    i = j := by
  let t := r - 1 - i
  have h := e t (by omega)
  rw [walk (by omega) t, walk hj t, Nat.mod_eq_of_lt (show i+t < r+1 by omega)] at h
  unfold mark at h
  have ht : i+t+1 = r := by omega
  rw [decide_eq_true ht] at h
  have eq := of_decide_eq_true h.symm
  by_cases small : j+t < r+1
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
      Nat.mod_eq_of_lt (show j+t-(r+1) < r+1 by omega)] at eq
    omega

private theorem windows (r : Nat) : Windows (List.range (r+1)) (turn r) (mark r) r := by
  intro i hi j hj e
  rw [List.mem_range] at hi hj
  by_cases a : i < r
  · exact earlier a (by omega) e
  by_cases b : j < r
  · exact (earlier b (by omega) (fun u hu => (e u hu).symm)).symm
  omega

private theorem perm (r : Nat) : ((List.range (r+1)).map (turn r)).Perm (List.range (r+1)) := by
  have e : (List.range r).map (turn r) = (List.range r).map Nat.succ := by
    apply List.map_congr_left
    intro i hi
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (List.mem_range.mp hi))
  conv => lhs; rw [List.range_succ, List.map_append, e, List.map_singleton]
  rw [List.range_succ_eq_map (n := r), show turn r r = 0 from Nat.mod_self _]
  exact List.perm_append_singleton ..

private theorem covers (r : Nat) : Covers (plan r) (List.range (r+1)) (turn r) := by
  constructor
  · intro _
    exact List.mem_range.mpr (Nat.zero_lt_succ r)
  · intro i hi
    have h := List.mem_range.mp hi
    exact ⟨(), i, h, (pos r i).trans (Nat.mod_eq_of_lt h)⟩

private theorem short (r : Nat) :
    Record (plan r) (turn r) (mark r) (List.range (r+1)) (stuck r) (mark r)
      (r-1) (samples r) := by
  constructor
  · intro _ t _
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right t r))
  · rintro ⟨⟩ t ht
    change t < r+1+(r-1) at ht
    rw [pos]
    by_cases small : t < r+1
    · rw [Nat.mod_eq_of_lt small]
      simp only [samples, Nat.min_eq_left (show t ≤ r by omega)]
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
        Nat.mod_eq_of_lt (show t-(r+1) < r+1 by omega)]
      simp only [samples, mark, Nat.min_eq_right (show r ≤ t by omega)]
      rw [decide_eq_false (show ¬ r+1 = r by omega),
        decide_eq_false (show ¬ t-(r+1)+1 = r by omega)]
  · intro _ t _
    unfold samples stuck
    exact congrArg some (by omega)

private theorem misses (positive : 0 < r) :
    ¬ ((List.range (r+1)).map (stuck r)).Perm ((List.range (r+1)).map some) := by
  intro h
  have zero : some 0 ∈ (List.range (r+1)).map some :=
    List.mem_map_of_mem (List.mem_range.mpr (Nat.zero_lt_succ _))
  obtain ⟨i, _, eq⟩ := List.mem_map.mp (h.symm.subset zero)
  have := Option.some.inj eq
  omega

/-- Sharpness of the r extra endpoints under the abstract observation
    hypotheses, with a binary label and a single reference cycle. -/
theorem tight (positive : 0 < r) :
    let ns := List.range (r+1)
    (ns.map (turn r)).Perm ns ∧
    Covers (plan r) ns (turn r) ∧ (plan r).pos (turn r) () (r+1) = 0 ∧
    Windows ns (turn r) (mark r) r ∧
    Record (plan r) (turn r) (mark r) ns (stuck r) (mark r) (r-1) (samples r) ∧
    ¬ (ns.map (stuck r)).Perm (ns.map some) ∧
    ∀ x, ¬ Record (plan r) (turn r) (mark r) ns (stuck r) (mark r) r x := by
  refine ⟨perm r, covers r, (pos r _).trans (Nat.mod_self _), windows r,
    short r, misses positive, ?_⟩
  intro x data
  obtain ⟨_, h⟩ := recover id List.nodup_range (Nat.le_refl _) positive
    (fun _ hi => (perm r).subset (List.mem_map_of_mem hi)) (covers r) (windows r) data
  exact misses positive (h.perm (perm r))

end OpenWalk.SharpTail
