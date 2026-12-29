import NamedRigidity

/- The colors are computed on integer representatives of the *final* edges.
   No congruence or parity assumption is needed for these results. -/
namespace AffineGrid
open AffineEnergy AffineEnergy.Named

abbrev Point (m : Nat) := Fin m × Fin m

variable {m : Nat}
def a (x : Point m) : Int := x.1.val
def b (x : Point m) : Int := x.2.val

theorem separated {x y : Point m} (ha : a x = a y) (hb : b x = b y) : x = y := by
  unfold a b at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def paint (R F : Point m → Point m) (x : Point m) : Color :=
  ⟨2*a (R x) - a x, b (R x) - a (R x) - 2*(a x + b x),
   2*b x - b (F x), 2*(b (F x) - a (F x)) + a x + b x⟩

def row (R F : Point m → Point m) (x : Point m) : Black :=
  ⟨a x, b x, -a x - b x, paint R F x⟩

variable {R F α : Point m → Point m}

theorem row_system {names : List (Point m)}
    (inv : ∀ x, R (α x) = x) (hα : (names.map α).Perm names)
    (hF : (names.map F).Perm names) : System names α F (row R F) := by
  refine ⟨hα, hF, ?_, ?_, ?_⟩
  all_goals
    intro x _
    simp only [row, paint, nextA, nextB, nextC, inv]
    omega

theorem zero_rows (names : List (Point m)) (F : Point m → Point m)
    (inv : ∀ x, R (α x) = x) : ZeroRows names α (row R F) := by
  constructor <;> intro x _ <;>
    simp only [white, whiteSum, blackSum, row, paint, inv] <;> omega

theorem row_separated (names : List (Point m)) (R F : Point m → Point m) :
    Separated names (row R F) := by
  intro x _ y _ ha hb
  exact separated ha hb

/-- Equality of the first r colors, following directed successors even
    when this wraps around a cycle many times. -/
def Agree {X C : Type} (p : X → C) (f : X → X) : Nat → X → X → Prop
  | 0, _, _ => True
  | k+1, x, y => p x = p y ∧ Agree p f k (f x) (f y)

def Resolves {X C : Type} (p : X → C) (f : X → X) (r : Nat) : Prop :=
  ∀ x y, Agree p f r x y → x = y

/-- The first projection expands by at least q. On its kernel,
    the second expands by at least q in the reverse direction. -/
def Triangular {X C : Type} (f : X → X) (p : X → C) (q : Nat)
    (u v : X → X → Int) : Prop :=
  ∀ x y, p x = p y → p (f x) = p (f y) →
    q*(u x y).natAbs ≤ (u (f x) (f y)).natAbs ∧
    (u x y = 0 → u (f x) (f y) = 0 ∧ q*(v (f x) (f y)).natAbs ≤ (v x y).natAbs ∧
      (v x y ≠ 0 → v (f x) (f y) ≠ 0))

private theorem growth {X C : Type} {f : X → X} {p : X → C}
    (u v : X → X → Int) (q M : Nat)
    (bound : ∀ x y, (u x y).natAbs ≤ M ∧ (v x y).natAbs ≤ M)
    (step : Triangular f p q u v)
    (k : Nat) (x y : X) (h : Agree p f (k+1) x y) :
    q^k * (u x y).natAbs ≤ M ∧
      (u x y = 0 → v x y ≠ 0 → q^k ≤ (v x y).natAbs) := by
  induction k generalizing x y with
  | zero =>
    have := bound x y
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  | succ k ih =>
    have edge := step x y h.1 h.2.1
    have tail := ih (f x) (f y) h.2
    rw [Nat.pow_succ]
    constructor
    · rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ edge.1) tail.1
    · intro hu hv
      obtain ⟨next, grows, nz⟩ := edge.2 hu
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (tail.2 next (nz hv))) grows

theorem resolve_projections {X C : Type} {f : X → X} {p : X → C}
    (u v : X → X → Int) (q M : Nat)
    (bound : ∀ x y, (u x y).natAbs ≤ M ∧ (v x y).natAbs ≤ M)
    (step : Triangular f p q u v)
    (indep : ∀ x y, u x y = 0 → v x y = 0 → x = y)
    {k : Nat} (wide : M < q^k) : Resolves p f (k+1) := by
  intro x y h
  have h' := growth u v q M bound step k x y h
  have hu : u x y = 0 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.le_mul_of_pos_right (q^k) (show 0 < (u x y).natAbs by omega)
    omega
  have := bound x y
  exact indep x y hu (by omega)

def uA (x y : Point m) := a x - a y
def vA (x y : Point m) := 5*(a x - a y) + 3*(b x - b y)
def uB (x y : Point m) := b x - b y
def vB (x y : Point m) := 3*(a x - a y) - 5*(b x - b y)
def uS (x y : Point m) := (a x - a y) + 4*(b x - b y)
def vS (x y : Point m) := (a x - a y) + (b x - b y)

theorem step_alpha (inv : ∀ x, R (α x) = x) {x y : Point m}
    (edge : paint R F (α x) = paint R F (α y)) :
    uA (α x) (α y) = 2*uA x y ∧ vA x y = 2*vA (α x) (α y) := by
  have h := congrArg Color.u edge
  have g := congrArg Color.v edge
  simp only [paint, inv, uA, vA] at h g ⊢
  omega

theorem step_beta {x y : Point m} (edge : paint R F x = paint R F y) :
    uB (F x) (F y) = 2*uB x y ∧ vB x y = 2*vB (F x) (F y) := by
  have h := congrArg Color.s edge
  have g := congrArg Color.t edge
  simp only [paint, uB, vB] at h g ⊢
  omega

theorem step_product (inv : ∀ x, R (α x) = x) {x y : Point m}
    (start : paint R F x = paint R F y)
    (finish : paint R F (α (F x)) = paint R F (α (F y))) :
    uS (α (F x)) (α (F y)) = -4*uS x y ∧ vS x y = -4*vS (α (F x)) (α (F y)) := by
  have h := congrArg Color.s start
  have g := congrArg Color.t start
  have h' := congrArg Color.u finish
  have g' := congrArg Color.v finish
  simp only [paint, inv, uS, vS] at h g h' g' ⊢
  omega

theorem product_power {k : Nat} (odd : m % 2 = 1) (wide : m ≤ 2^k) :
    5*(m-1) < 4^k := by
  rw [show 4 = 2*2 by decide, Nat.mul_pow]
  by_cases small : k < 2
  · have le : 2^k ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0 < 2^k * 2^k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  have le : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases edge : 2^k = 4
  · rw [edge]
    omega
  have mul := Nat.mul_le_mul_right (2^k) (show 5 ≤ 2^k by omega)
  omega

/-- The sharp window length is one plus any k with m ≤ 2^k.
    The alpha and beta cases use the other coordinate on the kernel
    of the first projection. The product uses both eigenvectors. -/
theorem all_windows (inv : ∀ x, R (α x) = x) (F : Point m → Point m)
    {k : Nat} (odd : m % 2 = 1) (wide : m ≤ 2^k) :
    Resolves (paint R F) α (k+1) ∧ Resolves (paint R F) F (k+1) ∧
    Resolves (paint R F) (α ∘ F) (k+1) := by
  have enough : m-1 < 2^k := by omega
  refine ⟨resolve_projections uA uB 2 _ ?_ ?_ ?_ enough,
    resolve_projections uB uA 2 _ ?_ ?_ ?_ enough,
    resolve_projections uS vS 4 _ ?_ ?_ ?_ (product_power odd wide)⟩
  · intro x y
    unfold uA uB a b
    omega
  · intro x y _ hy
    have := step_alpha inv hy
    simp only [uA, uB, vA] at this ⊢
    omega
  · intro x y h g
    simp only [uA, uB] at h g
    apply separated <;> omega
  · intro x y
    unfold uB uA a b
    omega
  · intro x y hx _
    have := step_beta hx
    simp only [uB, uA, vB] at this ⊢
    omega
  · intro x y h g
    simp only [uB, uA] at h g
    apply separated <;> omega
  · intro x y
    unfold uS vS a b
    omega
  · intro x y hx hy
    have := step_product inv hx hy
    simp only [Function.comp_apply]
    omega
  · intro x y h g
    simp only [uS, vS] at h g
    apply separated <;> omega

end AffineGrid
