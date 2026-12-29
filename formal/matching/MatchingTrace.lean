import Init

/-!
Simultaneous switches on disjoint pairs of blocks. All conditions on
observations, visits and support refer to the original trial.
-/

namespace MatchingSwitch

inductive State (O B V : Type) where
  | outside (o : O)
  | block (b : B) (v : V)

structure Table (O B V A : Type) where
  root : State O B V
  next : State O B V → Bool → State O B V
  output : State O B V → Bool → A

structure Trial (O B V A : Type) where
  table : Table O B V A
  input : Nat → Bool
  length : Nat

/-- All selected blocks are paired. Unselected states belong to O.
A bit is shared between mates. Bits on unused cells may be set to false. -/
structure Switch (B V : Type) where
  mate : B → B
  back : ∀ b, mate (mate b) = b
  distinct : ∀ b, mate b ≠ b
  bit : B → V → Bool → Bool
  shared : ∀ b v a, bit (mate b) v a = bit b v a

variable {O B V A : Type}

def Switch.toggle (S : Switch B V) (b : B) (e : Bool) : B :=
  if e then S.mate b else b

def Switch.move (S : Switch B V) (q : State O B V) (e : Bool) : State O B V :=
  match q with
  | .outside o => .outside o
  | .block b v => .block (S.toggle b e) v

@[simp] theorem Switch.move_false (S : Switch B V) (q : State O B V) :
    S.move q false = q := by
  cases q <;> rfl

/-- Exchange actual targets, including those of exits. Keep every output. -/
def Trial.switched (R : Trial O B V A) (S : Switch B V) : Trial O B V A :=
  { R with table := { R.table with next := fun q a =>
      match q with
      | .outside o => R.table.next (.outside o) a
      | .block b v => R.table.next (.block (S.toggle b (S.bit b v a)) v) a } }

def Trial.path (R : Trial O B V A) : Nat → State O B V
  | 0 => R.table.root
  | t+1 => R.table.next (R.path t) (R.input t)

def Trial.emit (R : Trial O B V A) (t : Nat) : A :=
  R.table.output (R.path t) (R.input t)

def Trial.Used (R : Trial O B V A) (b : B) (v : V) (a : Bool) : Prop :=
  ∃ t, t < R.length ∧ R.path t = .block b v ∧ R.input t = a

/-- These implications apply in both directions by involutivity.
No assumption on absent cells, no equality of actual exit targets. -/
structure Compatible (R : Trial O B V A) (S : Switch B V) : Prop where
  support : ∀ b v a, R.Used b v a → R.Used (S.mate b) v a
  output : ∀ b v a, R.Used b v a →
    R.table.output (.block (S.mate b) v) a = R.table.output (.block b v) a
  internal : ∀ b v a, R.Used b v a → ∀ w, R.table.next (.block b v) a = .block b w →
    R.table.next (.block (S.mate b) v) a = .block (S.mate b) w

def Trial.InBlock (R : Trial O B V A) (b : B) (t : Nat) : Prop :=
  ∃ v, R.path t = .block b v

/-- A consecutive stretch starting at an entrance, with d+1 source
positions. The special case s=0 allows a visit starting at the root. -/
def Trial.Stretch (R : Trial O B V A) (b : B) (s d : Nat) : Prop :=
  (s = 0 ∨ ¬ R.InBlock b (s-1)) ∧ ∀ i, s ≤ i → i ≤ s+d → R.InBlock b i

/-- Include the source of the departing edge. Its target can be the
beginning of another selected visit, even in the partner block. -/
def Trial.Visit (R : Trial O B V A) (b : B) (s d : Nat) : Prop :=
  R.Stretch b s d ∧ s+d < R.length ∧ ¬ R.InBlock b (s+d+1)

/-- Compute XOR on a stretch. The outside branch is only needed for
the running offset on a full path and never occurs within a visit. -/
def Trial.parity (R : Trial O B V A) (S : Switch B V) (s : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    match R.path (s+n) with
    | .outside _ => false
    | .block b v => R.parity S s n ^^ S.bit b v (R.input (s+n))

def Trial.offset (R : Trial O B V A) (S : Switch B V) (t : Nat) := R.parity S 0 t

def EvenVisits (R : Trial O B V A) (S : Switch B V) : Prop :=
  ∀ b s d, R.Visit b s d → R.parity S s (d+1) = false

variable {R : Trial O B V A} {S : Switch B V}

theorem Trial.offset_step (R : Trial O B V A) (S : Switch B V) (t : Nat) :
    R.offset S (t+1) = match R.path t with
      | .outside _ => false
      | .block b v => R.offset S t ^^ S.bit b v (R.input t) := by
  simp only [offset, parity, Nat.zero_add]

theorem Trial.restart {s : Nat} (h : R.offset S s = false) (n : Nat) :
    R.offset S (s+n) = R.parity S s n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Nat.add_succ, offset_step, parity, ih]

/-- Every visit starts at offset zero. This is proved from the parity
equation on each complete visit, including consecutive visits. -/
theorem EvenVisits.stretch (even : EvenVisits R S) (t : Nat) (ht : t < R.length) :
    ∀ b, R.InBlock b t →
      ∃ s d, t = s+d ∧ R.Stretch b s d ∧ R.offset S s = false := by
  induction t with
  | zero =>
    intro b hb
    refine ⟨0, 0, rfl, ⟨Or.inl rfl, ?_⟩, rfl⟩
    intro i _ hi
    exact Nat.eq_zero_of_le_zero hi ▸ hb
  | succ t ih =>
    intro b hb
    have lt := Nat.lt_trans (Nat.lt_succ_self t) ht
    by_cases prev : R.InBlock b t
    · obtain ⟨s, d, eq, ⟨start, inside⟩, reset⟩ := ih lt b prev
      refine ⟨s, d+1, congrArg Nat.succ eq, ⟨start, ?_⟩, reset⟩
      intro i lo hi
      by_cases le : i ≤ s+d
      · exact inside i lo le
      · have eqi : i = t+1 := by omega
        exact eqi.symm ▸ hb
    · refine ⟨t+1, 0, rfl, ⟨Or.inr prev, ?_⟩, ?_⟩
      · intro i lo hi
        exact (Nat.le_antisymm lo hi) ▸ hb
      cases q : R.path t with
      | outside o => rw [Trial.offset_step, q]
      | block c v =>
        obtain ⟨s, d, eq, seg, reset⟩ := ih lt c ⟨v, q⟩
        have left : ¬ R.InBlock c (t+1) := by
          rintro ⟨w, hw⟩
          obtain ⟨u, hu⟩ := hb
          have cb := (State.block.inj (hw.symm.trans hu)).1
          exact prev ⟨v, cb ▸ q⟩
        subst t
        rw [Nat.add_assoc, Trial.restart reset]
        exact even c s d ⟨seg, lt, left⟩

/-- On departure the last bit exactly cancels the incoming offset.
No cancellation of targets is used, even for equal exit destinations. -/
theorem EvenVisits.exit (even : EvenVisits R S) {t : Nat} (ht : t < R.length)
    {b : B} {v : V} (q : R.path t = .block b v) (left : ¬ R.InBlock b (t+1)) :
    R.offset S (t+1) = false ∧ R.offset S t = S.bit b v (R.input t) := by
  obtain ⟨s, d, eq, seg, reset⟩ := even.stretch t ht b ⟨v, q⟩
  have h : R.offset S (t+1) = false := by
    subst t
    rw [Nat.add_assoc, Trial.restart reset]
    exact even b s d ⟨seg, ht, left⟩
  refine ⟨h, ?_⟩
  rw [Trial.offset_step, q] at h
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ h

theorem Switch.exchange (S : Switch B V) (b : B) (v : V) (a e : Bool) :
    S.toggle (S.toggle b e) (S.bit (S.toggle b e) v a) =
    S.toggle b (e ^^ S.bit b v a) := by
  cases e with
  | false => simp [toggle]
  | true =>
    simp only [toggle, ite_true, S.shared]
    cases S.bit b v a <;> simp [S.back]

/-- The switched path changes only the side of a paired block. -/
theorem switched_path (comp : Compatible R S) (even : EvenVisits R S)
    (t : Nat) (ht : t ≤ R.length) :
    (R.switched S).path t = S.move (R.path t) (R.offset S t) := by
  induction t with
  | zero => exact (S.move_false R.table.root).symm
  | succ t ih =>
    have lt : t < R.length := ht
    rw [Trial.path, ih (Nat.le_of_lt lt)]
    cases q : R.path t with
    | outside o =>
      rw [Trial.offset_step, q, Switch.move_false, Trial.path, q]
      rfl
    | block b v =>
      change R.table.next (.block (S.toggle (S.toggle b (R.offset S t))
        (S.bit (S.toggle b (R.offset S t)) v (R.input t))) v) (R.input t) = _
      rw [S.exchange]
      have step : R.offset S (t+1) = (R.offset S t ^^ S.bit b v (R.input t)) := by
        rw [Trial.offset_step, q]
      rw [← step]
      by_cases inner : R.InBlock b (t+1)
      · obtain ⟨w, qw⟩ := inner
        rw [qw]
        rw [Trial.path, q] at qw
        cases R.offset S (t+1) with
        | false => exact qw
        | true => exact comp.internal b v _ ⟨t, lt, q, rfl⟩ w qw
      · rw [(even.exit lt q inner).1, Switch.move_false, Trial.path, q]
        rfl

theorem same_output (comp : Compatible R S) (even : EvenVisits R S)
    (t : Nat) (ht : t < R.length) : (R.switched S).emit t = R.emit t := by
  unfold Trial.emit
  rw [switched_path comp even t (Nat.le_of_lt ht)]
  cases q : R.path t with
  | outside o => rfl
  | block b v =>
    cases R.offset S t with
    | false => rfl
    | true => exact comp.output b v _ ⟨t, ht, q, rfl⟩

end MatchingSwitch
