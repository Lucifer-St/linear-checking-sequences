import Std

/- The two lists are independent and may contain repeated points.
   Scale the coordinates that would require division by two on BOTH
   sides of an edge.  This retains the exact integral matching equations. -/
namespace AffineEnergy

/- The paper writes U, V, D, T for u, v, s, t respectively. -/
structure Color where
  u : Int
  v : Int
  s : Int
  t : Int
  deriving DecidableEq

structure Black where
  a : Int
  b : Int
  c : Int
  color : Color
  deriving DecidableEq

structure White where
  A : Int
  B : Int
  C : Int
  deriving DecidableEq

abbrev Pair := Int × Int
def iBlack (x : Black) : Pair := (x.a, -x.b)
def rBlack (x : Black) : Pair := (x.a + x.color.u, -2 * x.c + x.color.v)
def fBlack (x : Black) : Pair := (-2 * x.b + x.color.s, x.c + x.color.t)
def iWhite (y : White) : Pair := (y.A, y.B)
def rWhite (y : White) : Pair := (2 * y.A, y.C)
def fWhite (y : White) : Pair := (y.B, 2 * y.C)

/-- The three bijections may be entirely different. Each equality of
    multisets matches the two coordinates of one edge as a pair. -/
structure Pairings (xs : List Black) (ys : List White) : Prop where
  I : (xs.map iBlack).Perm (ys.map iWhite)
  R : (xs.map rBlack).Perm (ys.map rWhite)
  F : (xs.map fBlack).Perm (ys.map fWhite)

abbrev View := Int × Color
def viewA (x : Black) : View := (x.a, x.color)
def viewB (x : Black) : View := (x.b, x.color)
def viewC (x : Black) : View := (x.c, x.color)

/-- Even the white coordinates may be forgotten in the three views. -/
structure SameViews (xs xs' : List Black) : Prop where
  a : (xs.map viewA).Perm (xs'.map viewA)
  b : (xs.map viewB).Perm (xs'.map viewB)
  c : (xs.map viewC).Perm (xs'.map viewC)

def blackSum (x : Black) := x.a + x.b + x.c
def whiteSum (y : White) := y.A + y.B + y.C
def Balanced (xs : List Black) (ys : List White) : Prop :=
  (∀ x ∈ xs, blackSum x = 0) ∧ (∀ y ∈ ys, whiteSum y = 0)

def squares {α : Type} (f : α → Int) (xs : List α) : Int :=
  (xs.map (fun x => (f x)^2)).sum

def energy (xs : List Black) (ys : List White) : Int :=
  squares blackSum xs + squares whiteSum ys

def scoreA (z : View) := 2*z.1^2 + (z.1 + z.2.u)*z.2.v
def scoreB (z : View) := 2*z.1^2 - 2*z.1*z.2.t + z.2.s*z.2.t
def scoreC (z : View) :=
  z.1^2 + (-2*z.1 + z.2.v)^2 + (z.2.s - 2*z.2.u)*z.1

/- Allocate A²+B²+2AB to I, C²+2AC to R, and 2BC to F. -/
def termI (p : Pair) := p.1^2 + p.2^2 + 2*p.1*p.2
def termR (p : Pair) := p.2^2 + p.1*p.2
def termF (p : Pair) := p.1*p.2

theorem white_expand (y : White) :
    (whiteSum y)^2 = termI (iWhite y) + termR (rWhite y) + termF (fWhite y) := by
  simp only [whiteSum, termI, termR, termF, iWhite, rWhite, fWhite]
  grind

theorem black_expand (x : Black) :
    (blackSum x)^2 + termI (iBlack x) + termR (rBlack x) + termF (fBlack x) =
      scoreA (viewA x) + scoreB (viewB x) + scoreC (viewC x) := by
  simp only [blackSum, termI, termR, termF, iBlack, rBlack, fBlack,
             scoreA, scoreB, scoreC, viewA, viewB, viewC]
  grind

private theorem sum_perm {s t : List Int} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem white_total (ys : List White) :
    squares whiteSum ys =
      ((ys.map iWhite).map termI).sum + ((ys.map rWhite).map termR).sum +
      ((ys.map fWhite).map termF).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold squares at *
    simp only [List.map_cons, List.sum_cons, white_expand y, ih]
    omega

private theorem black_total (xs : List Black) :
    squares blackSum xs + ((xs.map iBlack).map termI).sum +
      ((xs.map rBlack).map termR).sum + ((xs.map fBlack).map termF).sum =
      ((xs.map viewA).map scoreA).sum + ((xs.map viewB).map scoreB).sum +
      ((xs.map viewC).map scoreC).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold squares at *
    have row := black_expand x
    simp only [List.map_cons, List.sum_cons]
    omega

variable {xs xs' : List Black} {ys ys' : List White}

/-- The entire energy is the sum of three statistics, one per view. -/
theorem decompose (h : Pairings xs ys) :
    energy xs ys =
      ((xs.map viewA).map scoreA).sum + ((xs.map viewB).map scoreB).sum +
      ((xs.map viewC).map scoreC).sum := by
  rw [energy, white_total, ← sum_perm (h.I.map termI), ← sum_perm (h.R.map termR),
      ← sum_perm (h.F.map termF), ← black_total]
  omega

theorem energy_eq (h : Pairings xs ys) (h' : Pairings xs' ys')
    (views : SameViews xs xs') : energy xs ys = energy xs' ys' := by
  rw [decompose h, decompose h', sum_perm (views.a.map scoreA),
      sum_perm (views.b.map scoreB), sum_perm (views.c.map scoreC)]

private theorem nonneg {α : Type} (f : α → Int) (l : List α) : 0 ≤ squares f l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.add_nonneg (Int.sq_nonneg (f x)) ih

theorem squares_zero_iff {α : Type} (f : α → Int) (l : List α) :
    squares f l = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [squares]
  | cons x l ih =>
    rw [List.forall_mem_cons, ← ih]
    change (f x)^2 + squares f l = 0 ↔ _
    constructor
    · intro h
      have tail := nonneg f l
      have head := Int.sq_nonneg (f x)
      have sq : (f x)^2 = 0 := by omega
      have z : squares f l = 0 := by omega
      rw [Int.pow_succ, Int.pow_one, Int.mul_eq_zero] at sq
      exact ⟨sq.elim id id, z⟩
    · rintro ⟨hx, hl⟩
      simp [hx, hl]

theorem energy_zero_iff (xs : List Black) (ys : List White) :
    energy xs ys = 0 ↔ Balanced xs ys := by
  rw [energy, Balanced, ← squares_zero_iff, ← squares_zero_iff]
  have b := nonneg blackSum xs
  have w := nonneg whiteSum ys
  omega

/-- Only the reference lists are assumed to have zero row sums. -/
theorem transfer (h : Pairings xs ys) (h' : Pairings xs' ys')
    (views : SameViews xs xs') (ref : Balanced xs ys) : Balanced xs' ys' := by
  rw [← energy_zero_iff, ← energy_eq h h' views]
  exact (energy_zero_iff xs ys).mpr ref

/- A directed cycle cover can be specified by a list of arcs.  Both lists
   of endpoints must enumerate the same vertices with full multiplicity. -/
private theorem reindex {ι κ : Type} {vertices : List ι} {arcs : List κ}
    {p : κ → ι} (d : ι → Int) (hp : (arcs.map p).Perm vertices) :
    squares (fun e => d (p e)) arcs = squares d vertices := by
  simpa only [squares, List.map_map, Function.comp_def] using
    sum_perm (hp.map (fun i => (d i)^2))

private theorem scale {κ : Type} (arcs : List κ) (f g : κ → Int) (k : Int)
    (h : ∀ e ∈ arcs, g e = k*f e) : squares g arcs = k^2 * squares f arcs := by
  induction arcs with
  | nil => simp [squares]
  | cons e es ih =>
    obtain ⟨he, hs⟩ := List.forall_mem_cons.mp h
    change (g e)^2 + squares g es = k^2 * ((f e)^2 + squares f es)
    rw [he, ih hs]
    grind

/-- On a common directed cycle cover with common offsets there is
    at most one integral solution whenever k² ≠ 1. -/
theorem affine_unique {ι κ : Type} {vertices : List ι} {arcs : List κ}
    {src dst : κ → ι} (hs : (arcs.map src).Perm vertices)
    (ht : (arcs.map dst).Perm vertices)
    (k : Int) (hk : k^2 ≠ 1) (offset : κ → Int) (f g : ι → Int)
    (hf : ∀ e ∈ arcs, f (dst e) = k*f (src e) + offset e)
    (hg : ∀ e ∈ arcs, g (dst e) = k*g (src e) + offset e) :
    ∀ i ∈ vertices, f i = g i := by
  let d (i : ι) := f i - g i
  have diff : ∀ e ∈ arcs, d (dst e) = k * d (src e) := by
    intro e he
    dsimp only [d]
    rw [hf e he, hg e he, Int.mul_sub]
    omega
  have eq := scale arcs (fun e => d (src e)) (fun e => d (dst e)) k diff
  rw [reindex d ht, reindex d hs] at eq
  have zero : (k^2 - 1) * squares d vertices = 0 := by
    rw [Int.sub_mul, Int.one_mul, ← eq, Int.sub_self]
  have z := (Int.mul_eq_zero.mp zero).resolve_left (by omega)
  intro i hi
  have h := (squares_zero_iff d vertices).mp z i hi
  dsimp only [d] at h
  omega

/- In each pair of ports the white coordinates can be eliminated.
   α = R⁻¹ I and β = I⁻¹ F give forward recurrences; S = R⁻¹ F gives
   a backward one. These definitions keep the directed arcs in word order. -/
def nextA (x y : Black) : Prop := y.a = 2*x.a + (-y.color.u)
def nextB (x y : Black) : Prop := y.b = 2*x.b + (-x.color.s)
def nextC (x y : Black) : Prop := x.c = -4*y.c + (2*y.color.v - x.color.t)

theorem nextA_of_ports {x y : Black} {w : White}
    (hi : iBlack x = iWhite w) (hr : rBlack y = rWhite w) : nextA x y := by
  simp only [iBlack, iWhite, rBlack, rWhite, Prod.mk.injEq, nextA] at *
  omega

theorem nextB_of_ports {x y : Black} {w : White}
    (hf : fBlack x = fWhite w) (hi : iBlack y = iWhite w) : nextB x y := by
  simp only [fBlack, fWhite, iBlack, iWhite, Prod.mk.injEq, nextB] at *
  omega

theorem nextC_of_ports {x y : Black} {w : White}
    (hf : fBlack x = fWhite w) (hr : rBlack y = rWhite w) : nextC x y := by
  simp only [fBlack, fWhite, rBlack, rWhite, Prod.mk.injEq, nextC] at *
  omega

/-- A witness of aligned positions in a single family of directed color
    words. Its index set, arcs and two enumerations need not be shared
    with either other family. Repeated colors and repeated rows are allowed. -/
structure Alignment (edge : Black → Black → Prop) (xs xs' : List Black) where
  Index : Type
  vertices : List Index
  arcs : List (Index × Index)
  outgoing : (arcs.map Prod.fst).Perm vertices
  incoming : (arcs.map Prod.snd).Perm vertices
  left : Index → Black
  right : Index → Black
  visitLeft : (vertices.map left).Perm xs
  visitRight : (vertices.map right).Perm xs'
  color : ∀ i ∈ vertices, (left i).color = (right i).color
  stepLeft : ∀ e ∈ arcs, edge (left e.1) (left e.2)
  stepRight : ∀ e ∈ arcs, edge (right e.1) (right e.2)

namespace Alignment
variable {edge : Black → Black → Prop}

private theorem first (h : Alignment edge xs xs') {e} (he : e ∈ h.arcs) :
    (h.left e.1).color = (h.right e.1).color :=
  h.color _ (h.outgoing.mem_iff.mp (List.mem_map_of_mem he))

private theorem second (h : Alignment edge xs xs') {e} (he : e ∈ h.arcs) :
    (h.left e.2).color = (h.right e.2).color :=
  h.color _ (h.incoming.mem_iff.mp (List.mem_map_of_mem he))

theorem matchA (h : Alignment nextA xs xs') :
    ∀ i ∈ h.vertices, (h.left i).a = (h.right i).a := by
  refine affine_unique h.outgoing h.incoming 2 (by decide)
    (fun e => -(h.left e.2).color.u) (fun i => (h.left i).a) (fun i => (h.right i).a)
    h.stepLeft ?_
  intro e he
  rw [h.second he]
  exact h.stepRight e he

theorem matchB (h : Alignment nextB xs xs') :
    ∀ i ∈ h.vertices, (h.left i).b = (h.right i).b := by
  refine affine_unique h.outgoing h.incoming 2 (by decide)
    (fun e => -(h.left e.1).color.s) (fun i => (h.left i).b) (fun i => (h.right i).b)
    h.stepLeft ?_
  intro e he
  rw [h.first he]
  exact h.stepRight e he

theorem matchC (h : Alignment nextC xs xs') :
    ∀ i ∈ h.vertices, (h.left i).c = (h.right i).c := by
  refine affine_unique h.incoming h.outgoing (-4) (by decide)
    (fun e => 2*(h.left e.2).color.v - (h.left e.1).color.t)
    (fun i => (h.left i).c) (fun i => (h.right i).c) h.stepLeft ?_
  intro e he
  rw [h.second he, h.first he]
  exact h.stepRight e he

private theorem project (h : Alignment edge xs xs') (f : Black → Int)
    (matchValue : ∀ i ∈ h.vertices, f (h.left i) = f (h.right i)) :
    (xs.map (fun x => (f x, x.color))).Perm (xs'.map (fun x => (f x, x.color))) := by
  let p (x : Black) : View := (f x, x.color)
  have eq : (h.vertices.map h.left).map p = (h.vertices.map h.right).map p := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun i hi => Prod.ext (matchValue i hi) (h.color i hi))
  exact (h.visitLeft.symm.map p).trans (eq ▸ h.visitRight.map p)

end Alignment

theorem views_of_alignments (a : Alignment nextA xs xs') (b : Alignment nextB xs xs')
    (c : Alignment nextC xs xs') : SameViews xs xs' :=
  ⟨a.project Black.a a.matchA, b.project Black.b b.matchB, c.project Black.c c.matchC⟩

theorem transfer_aligned (h : Pairings xs ys) (h' : Pairings xs' ys')
    (a : Alignment nextA xs xs') (b : Alignment nextB xs xs')
    (c : Alignment nextC xs xs') (ref : Balanced xs ys) : Balanced xs' ys' :=
  transfer h h' (views_of_alignments a b c) ref

end AffineEnergy
