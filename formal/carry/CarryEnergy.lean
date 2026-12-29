import Std

/- A finite list enumerates the names. A permutation is only required
   on that list. The sums and all coordinate equations use integers. -/
namespace Carry

structure Row where
  a : Int
  b : Int
  c : Int
  U : Int
  V : Int
  T : Int
  k : Int
  deriving DecidableEq

variable {ι : Type} {X : List ι} {α β f : ι → ι} {p : ι → Row}

def total (X : List ι) (g : ι → Int) : Int := (X.map g).sum

theorem inside (h : (X.map f).Perm X) {i : ι} (hi : i ∈ X) : f i ∈ X :=
  h.mem_iff.mp (List.mem_map_of_mem hi)

private theorem sum_perm {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem reindex (h : (X.map f).Perm X) (u v : ι → Int)
    (eq : ∀ i ∈ X, u (f i) = v i) : total X u = total X v := by
  have e : (X.map f).map u = X.map v := by
    rw [List.map_map]
    exact List.map_congr_left eq
  exact (sum_perm (h.map u)).symm.trans (congrArg List.sum e)

private theorem addThree (x y u v w : ι → Int)
    (eq : ∀ i ∈ X, x i + y i = u i + v i + w i) :
    total X x + total X y = total X u + total X v + total X w := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp eq
    have tail := ih ht
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sq_nonneg (X : List ι) (g : ι → Int) :
    0 ≤ total X (fun i => (g i)^2) := by
  induction X with
  | nil => exact Int.le_refl _
  | cons i X ih => exact Int.add_nonneg (Int.sq_nonneg _) ih

theorem sq_zero_iff (X : List ι) (g : ι → Int) :
    total X (fun i => (g i)^2) = 0 ↔ ∀ i ∈ X, g i = 0 := by
  induction X with
  | nil => simp [total]
  | cons i X ih =>
    rw [List.forall_mem_cons, ← ih]
    change (g i)^2 + total X (fun j => (g j)^2) = 0 ↔ _
    constructor
    · intro h
      have tail := sq_nonneg X g
      have head := Int.sq_nonneg (g i)
      have z : (g i)^2 = 0 := by omega
      refine ⟨?_, by omega⟩
      rw [Int.pow_succ, Int.pow_one, Int.mul_eq_zero] at z
      exact z.elim id id
    · rintro ⟨hi, ht⟩
      simp [hi, ht]

/-- Follow n directed edges starting at i. -/
def walk (α : ι → ι) : Nat → ι → ι
  | 0, i => i
  | n+1, i => walk α n (α i)

/-- Each orbit reaches an edge with target multiplier two. -/
def Marked (X : List ι) (α : ι → ι) (k : ι → Int) :=
  ∀ i ∈ X, ∃ n, k (α (walk α n i)) = 2

/-- A common point can be reached from every position. -/
def OneOrbit (X : List ι) (α : ι → ι) :=
  ∃ base, ∀ i ∈ X, ∃ n, walk α n i = base

private theorem uniform (X : List ι) (d : ι → Int) (c : Int)
    (eq : ∀ i ∈ X, d i = c) : total X d = (X.length : Int)*c := by
  induction X with
  | nil => simp [total]
  | cons i X ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp eq
    change d i + total X d = _
    rw [hi, ih ht, List.length_cons, show ((X.length + 1 : Nat) : Int) =
      (X.length : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    omega

/-- The discrepancy is constant across every edge by a sum of squares.
    It vanishes on marked cycles. On one orbit, a zero sum suffices. -/
theorem doubling_zero (h : (X.map α).Perm X) (k d : ι → Int)
    (small : ∀ i ∈ X, k i = 1 ∨ k i = 2)
    (control : Marked X α k ∨ (OneOrbit X α ∧ total X d = 0))
    (recurrence : ∀ i ∈ X, d i = k (α i)*d (α i)) : ∀ i ∈ X, d i = 0 := by
  let e (i : ι) := d i - d (α i)
  have localEq : ∀ i ∈ X, (d i)^2 = (d (α i))^2 + 3*(e i)^2 := by
    intro i hi
    dsimp only [e]
    rw [recurrence i hi]
    rcases small _ (inside h hi) with hk | hk <;> rw [hk] <;> grind
  have eq : total X (fun i => (d i)^2) = total X (fun i => (d (α i))^2) +
      3 * total X (fun i => (e i)^2) := by
    clear h control small recurrence
    induction X with
    | nil => simp [total]
    | cons i X ih =>
      obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp localEq
      have tail := ih ht
      unfold total at *
      simp only [List.map_cons, List.sum_cons]
      omega
  rw [← reindex h (fun i => (d i)^2) (fun i => (d (α i))^2) (fun _ _ => rfl)] at eq
  have same := (sq_zero_iff X e).mp (by omega)
  rcases control with mark | ⟨⟨base, orbit⟩, zero⟩
  case inr =>
    have along (n : Nat) : ∀ i ∈ X, d i = d (walk α n i) := by
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro i hi
        have step := same i hi
        dsimp only [e] at step
        exact Eq.trans (by omega : d i = d (α i)) (ih _ (inside h hi))
    have constant : ∀ i ∈ X, d i = d base := by
      intro i hi
      obtain ⟨n, hn⟩ := orbit i hi
      exact (along n i hi).trans (congrArg d hn)
    rw [uniform X d (d base) constant] at zero
    intro i hi
    have len := List.length_pos_of_mem hi
    exact (constant i hi).trans ((Int.mul_eq_zero.mp zero).resolve_left (by omega))
  have propagate (n : Nat) : ∀ i ∈ X, k (α (walk α n i)) = 2 → d i = 0 := by
    induction n with
    | zero =>
      intro i hi hk
      change k (α i) = 2 at hk
      have lhs := recurrence i hi
      rw [hk] at lhs
      have rhs := same i hi
      dsimp only [e] at rhs
      omega
    | succ n ih =>
      intro i hi hk
      rw [recurrence i hi, ih _ (inside h hi) hk, Int.mul_zero]
  intro i hi
  obtain ⟨n, hn⟩ := mark i hi
  exact propagate n i hi hn

def whiteC (α : ι → ι) (p : ι → Row) (i : ι) :=
  -((p (α i)).k*(p (α i)).c) + (p (α i)).V
def blackSum (x : Row) := x.a + x.b + x.c
def whiteSum (α : ι → ι) (p : ι → Row) (i : ι) := (p i).a - (p i).b + whiteC α p i

/-- The three edge equations do not include a zero-sum assumption. -/
structure System (X : List ι) (α β : ι → ι) (p : ι → Row) : Prop where
  alpha : (X.map α).Perm X
  beta : (X.map β).Perm X
  a : ∀ i ∈ X, (p (α i)).a + (p (α i)).U = (p (α i)).k*(p i).a
  b : ∀ i ∈ X, (p (β i)).b = (p i).b
  c : ∀ i ∈ X, whiteC α p (β i) = (p i).c + (p i).T

def energy (X : List ι) (α : ι → ι) (p : ι → Row) :=
  total X (fun i => (blackSum (p i))^2) + total X (fun i => (whiteSum α p i)^2)

def Balanced (X : List ι) (α : ι → ι) (p : ι → Row) : Prop :=
  (∀ i ∈ X, blackSum (p i) = 0) ∧ (∀ i ∈ X, whiteSum α p i = 0)

theorem energy_zero_iff (X : List ι) (α : ι → ι) (p : ι → Row) :
    energy X α p = 0 ↔ Balanced X α p := by
  rw [energy, Balanced, ← sq_zero_iff X (fun i => blackSum (p i)), ← sq_zero_iff X (whiteSum α p)]
  have h := sq_nonneg X (fun i => blackSum (p i))
  have k := sq_nonneg X (whiteSum α p)
  omega

def scoreA (α : ι → ι) (p : ι → Row) (i : ι) :=
  2*(p i).a^2 + 2*(p i).a*(p (α i)).V
def scoreB (x : Row) := 2*x.b^2 - 2*x.b*x.T
def scoreS (x : Row) := x.c^2 + (x.c+x.T)^2 - 2*x.U*x.c

/- Retain 2aV at the source of α. Move the rest of 2aC through α
   and C²−2bC through β. Each move uses its own permutation. -/
private def base (α : ι → ι) (p : ι → Row) (i : ι) :=
  let x := p i
  scoreA α p i + 2*x.b^2 + x.c^2 + 2*x.a*x.c + 2*x.b*x.c
private def ac (x : Row) := -2*(x.a+x.U)*x.c
private def bc (x : Row) := (x.c+x.T)^2 - 2*x.b*(x.c+x.T)
private def whiteBC (α : ι → ι) (p : ι → Row) (i : ι) :=
  (whiteC α p i)^2 - 2*(p i).b*whiteC α p i

private theorem expand (h : System X α β p) (i : ι) (hi : i ∈ X) :
    (blackSum (p i))^2 + (whiteSum α p i)^2 =
      base α p i + ac (p (α i)) + whiteBC α p i := by
  simp only [blackSum, whiteSum, base, scoreA, ac, whiteBC, whiteC, h.a i hi]
  grind

private theorem project (X : List ι) (α : ι → ι) (p : ι → Row) :
    total X (base α p) + total X (fun i => ac (p i)) +
      total X (fun i => bc (p i)) =
    total X (scoreA α p) + total X (fun i => scoreB (p i)) +
      total X (fun i => scoreS (p i)) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    have row : base α p i + ac (p i) + bc (p i) =
        scoreA α p i + scoreB (p i) + scoreS (p i) := by
      unfold base ac bc scoreA scoreB scoreS
      grind
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The α, β and αβ readings carry separate statistics. -/
theorem decompose (h : System X α β p) :
    energy X α p =
      total X (scoreA α p) + total X (fun i => scoreB (p i)) +
      total X (fun i => scoreS (p i)) := by
  have A := reindex h.alpha (fun i => ac (p i)) (fun i => ac (p (α i))) (fun _ _ => rfl)
  have B := reindex h.beta (whiteBC α p) (fun i => bc (p i)) (by
    intro i hi
    unfold whiteBC bc
    rw [h.b i hi, h.c i hi])
  rw [energy, addThree _ _ (base α p) (fun i => ac (p (α i)))
      (whiteBC α p) (expand h), ← A, B, project]

private theorem total_add (X : List ι) (x y : ι → Int) :
    total X (fun i => x i + y i) = total X x + total X y := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- In the constant-two case, the first statistic can also be read
    directly at a vertex without referring to its successor. -/
theorem decompose_two (h : System X α β p) (two : ∀ i ∈ X, (p i).k = 2) :
    energy X α p =
      total X (fun i => 2*(p i).a^2 + ((p i).a+(p i).U)*(p i).V) +
      total X (fun i => scoreB (p i)) + total X (fun i => scoreS (p i)) := by
  have move := reindex h.alpha (fun i => ((p i).a+(p i).U)*(p i).V)
    (fun i => 2*(p i).a*(p (α i)).V) (by
      intro i hi
      rw [h.a i hi, two _ (inside h.alpha hi)])
  rw [decompose h, show scoreA α p = (fun i => 2*(p i).a^2 +
    2*(p i).a*(p (α i)).V) from rfl, total_add X (fun i => 2*(p i).a^2)
      (fun i => 2*(p i).a*(p (α i)).V), ← move, ← total_add]

end Carry
