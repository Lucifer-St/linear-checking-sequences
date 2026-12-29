import MatchingTrace

/-!
The equality relation on source positions determines which original
blocks were paired. Equality is tested along the modified path. All
membership tests and cell support come from the original path.
-/

namespace MatchingSwitch

variable {O B V A : Type}

/-- Neither index may be the final target. -/
def Joined (R : Trial O B V A) (P : Nat → State O B V) (b c : B) : Prop :=
  ∃ i j, i < R.length ∧ j < R.length ∧ R.InBlock b i ∧ R.InBlock c j ∧ P i = P j

def Trial.Exits (R : Trial O B V A) (b : B) (v : V) (a : Bool) : Prop :=
  ¬ ∃ w, R.table.next (.block b v) a = .block b w

/-- The potential z is unconstrained at local vertices absent from the
source support. An edge equation is imposed only on used cells. -/
def Gradient (R : Trial O B V A) (S : Switch B V) (b : B) (z : V → Bool) : Prop :=
  ∀ v a, R.Used b v a →
    (∀ w, R.table.next (.block b v) a = .block b w → S.bit b v a = (z v ^^ z w)) ∧
    (R.Exits b v a → S.bit b v a = z v)

variable {R : Trial O B V A} {S T : Switch B V} {b c : B}

/-- Different offsets on opposite sides of one pair make the sides coincide. -/
theorem Switch.same_offset (S : Switch B V) (b : B) (e f : Bool)
    (sep : S.toggle b e ≠ S.toggle (S.mate b) f) : e = f := by
  cases e <;> cases f
  · rfl
  · exact False.elim (sep (S.back b).symm)
  · exact False.elim (sep rfl)
  · rfl

theorem offsets_agree (comp : Compatible R S) (even : EvenVisits R S)
    (sep : ¬ Joined R (R.switched S).path b (S.mate b)) {i j : Nat} {v : V}
    (hi : i < R.length) (hj : j < R.length)
    (qi : R.path i = .block b v) (qj : R.path j = .block (S.mate b) v) :
    R.offset S i = R.offset S j := by
  apply S.same_offset b
  intro h
  apply sep
  refine ⟨i, j, hi, hj, ⟨v, qi⟩, ⟨v, qj⟩, ?_⟩
  rw [switched_path comp even i (Nat.le_of_lt hi), switched_path comp even j (Nat.le_of_lt hj),
      qi, qj]
  exact congrArg (fun u => State.block u v) h

/-- Every occurrence of a local source in b has the same offset. A
single occurrence of its mate suffices, obtained from common support. -/
theorem potential (comp : Compatible R S) (even : EvenVisits R S)
    (sep : ¬ Joined R (R.switched S).path b (S.mate b)) :
    ∃ z : V → Bool, ∀ v i, i < R.length → R.path i = .block b v → z v = R.offset S i := by
  have each (v : V) : ∃ e : Bool, ∀ i, i < R.length → R.path i = .block b v →
      e = R.offset S i := by
    by_cases used : ∃ a, R.Used b v a
    · obtain ⟨a, ha⟩ := used
      obtain ⟨j, hj, qj, _⟩ := comp.support b v a ha
      exact ⟨R.offset S j, fun _ hi qi => (offsets_agree comp even sep hi hj qi qj).symm⟩
    · exact ⟨false, fun i hi qi => False.elim (used ⟨R.input i, i, hi, qi, rfl⟩)⟩
  exact ⟨fun v => (each v).choose, fun v => (each v).choose_spec⟩

/-- No cross-block source coincidence forces a gradient on the used
cells. An internal successor must itself be a source. This is where
the restriction on the last target is used. -/
theorem gradient_of_no_join (comp : Compatible R S) (even : EvenVisits R S)
    (last : ¬ R.InBlock b R.length)
    (sep : ¬ Joined R (R.switched S).path b (S.mate b)) :
    ∃ z, Gradient R S b z := by
  obtain ⟨z, atSource⟩ := potential comp even sep
  refine ⟨z, ?_⟩
  intro v a used
  obtain ⟨t, ht, q, rfl⟩ := used
  have atv := atSource v t ht q
  constructor
  · intro w edge
    have next : R.path (t+1) = .block b w := by
      rw [Trial.path, q, edge]
    have lt : t+1 < R.length := by
      have ne : t+1 ≠ R.length := fun eq => last ⟨w, eq ▸ next⟩
      exact Nat.lt_of_le_of_ne ht ne
    rw [atv, atSource w (t+1) lt next, Trial.offset_step, q]
    exact (show ∀ e x : Bool, x = (e ^^ (e ^^ x)) by decide) _ _
  · intro exit
    have left : ¬ R.InBlock b (t+1) := by
      rintro ⟨w, next⟩
      rw [Trial.path, q] at next
      exact exit ⟨w, next⟩
    exact (even.exit ht q left).2.symm.trans atv.symm

theorem join_of_nongradient (comp : Compatible R S) (even : EvenVisits R S)
    (last : ¬ R.InBlock b R.length) (ng : ¬ ∃ z, Gradient R S b z) :
    Joined R (R.switched S).path b (S.mate b) := by
  exact Classical.byContradiction fun sep => ng (gradient_of_no_join comp even last sep)

/-- A coincidence across different original blocks can only be within
one pair. No hypothesis about gradients is needed in this direction. -/
theorem mate_of_join (comp : Compatible R S) (even : EvenVisits R S) (ne : b ≠ c)
    (join : Joined R (R.switched S).path b c) : S.mate b = c := by
  obtain ⟨i, j, hi, hj, ⟨v, qi⟩, ⟨w, qj⟩, eq⟩ := join
  rw [switched_path comp even i (Nat.le_of_lt hi), switched_path comp even j (Nat.le_of_lt hj),
      qi, qj] at eq
  have side := (State.block.inj eq).1
  cases ei : R.offset S i <;> cases ej : R.offset S j <;> rw [ei, ej] at side
  · exact False.elim (ne side)
  · exact (congrArg S.mate side).trans (S.back c)
  · exact side
  · exact False.elim (ne ((S.back b).symm.trans ((congrArg S.mate side).trans (S.back c))))

/-- Hypotheses supplied by the partial templates and the separate
choice of a common nongradient for each pair. -/
structure Admissible (R : Trial O B V A) (S : Switch B V) : Prop where
  comp : Compatible R S
  even : EvenVisits R S
  last : ∀ b, ¬ R.InBlock b R.length
  nongradient : ∀ b, ¬ ∃ z, Gradient R S b z

theorem recover_pair (h : Admissible R S) (ne : b ≠ c) :
    Joined R (R.switched S).path b c ↔ S.mate b = c := by
  constructor
  · exact mate_of_join h.comp h.even ne
  · rintro rfl
    exact join_of_nongradient h.comp h.even (h.last b) (h.nongradient b)

/-- Even one-way preservation of source coincidences determines the
matching. No endpoint and no output comparisons are required here. -/
theorem recover_matching (hS : Admissible R S) (hT : Admissible R T)
    (pres : ∀ i j, i < R.length → j < R.length →
      (R.switched S).path i = (R.switched S).path j →
      (R.switched T).path i = (R.switched T).path j) :
    S.mate = T.mate := by
  funext b
  have ne := (S.distinct b).symm
  obtain ⟨i, j, hi, hj, hb, hc, eq⟩ := (recover_pair hS ne).mpr rfl
  exact ((recover_pair hT ne).mp ⟨i, j, hi, hj, hb, hc, pres i j hi hj eq⟩).symm

/-- Every rooted isomorphism induces such a map. Bijectivity and output
preservation are unnecessary for the obstruction. -/
def Hom (M N : Table O B V A) (f : State O B V → State O B V) : Prop :=
  f M.root = N.root ∧ ∀ q a, f (M.next q a) = N.next (f q) a

theorem Hom.path {U W : Trial O B V A} {f : State O B V → State O B V}
    (h : Hom U.table W.table f) (same : U.input = W.input) (t : Nat) :
    f (U.path t) = W.path t := by
  induction t with
  | zero => exact h.1
  | succ t ih => rw [Trial.path, Trial.path, h.2, ih, same]

theorem no_hom_to_original (h : Admissible R S) (b : B) :
    ¬ ∃ f, Hom (R.switched S).table R.table f := by
  rintro ⟨f, hf⟩
  obtain ⟨i, j, _, _, ⟨v, qi⟩, ⟨w, qj⟩, eq⟩ := (recover_pair h (S.distinct b).symm).mpr rfl
  have path := Hom.path (U := R.switched S) (W := R) hf rfl
  have orig := (path i).symm.trans ((congrArg f eq).trans (path j))
  rw [qi, qj] at orig
  exact S.distinct b (State.block.inj orig).1.symm

theorem no_hom_of_different_matchings (hS : Admissible R S) (hT : Admissible R T)
    (ne : S.mate ≠ T.mate) :
    ¬ ∃ f, Hom (R.switched S).table (R.switched T).table f := by
  rintro ⟨f, hf⟩
  have path := Hom.path (U := R.switched S) (W := R.switched T) hf rfl
  apply ne
  apply recover_matching hS hT
  intro i j _ _ eq
  exact (path i).symm.trans ((congrArg f eq).trans (path j))

/-- An arbitrary family of distinct matchings yields the same observed
response and pairwise nonisomorphic complete tables on the same states. -/
theorem realizations {I : Type} (family : I → Switch B V)
    (ok : ∀ i, Admissible R (family i))
    (distinct : ∀ i j, i ≠ j → (family i).mate ≠ (family j).mate) :
    (∀ i t, t < R.length → (R.switched (family i)).emit t = R.emit t) ∧
    (∀ i j, i ≠ j →
      ¬ ∃ f, Hom (R.switched (family i)).table (R.switched (family j)).table f) := by
  exact ⟨fun i => same_output (ok i).comp (ok i).even,
    fun i j ne => no_hom_of_different_matchings (ok i) (ok j) (distinct i j ne)⟩

end MatchingSwitch
