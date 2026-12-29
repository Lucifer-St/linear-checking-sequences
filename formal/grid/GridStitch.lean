import GridWindows
import GridSplice

namespace AffineGrid

variable {m : Nat}

def rows (xs : List (Fin m)) : List (Point m) :=
  xs.flatMap (fun x => (List.finRange m).map (fun y => (x,y)))

private theorem rows_nodup {xs : List (Fin m)} (hx : xs.Nodup) : (rows xs).Nodup := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    change List.Nodup (((List.finRange m).map (fun y => (x,y))) ++ rows xs)
    apply List.pairwise_append.mpr
    refine ⟨?_, ih hx.2, ?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun _ eq => by grind) (List.nodup_finRange m)
    · intro u hu v hv eq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨z, hz, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact hx.1 ((Prod.mk.inj eq).1.symm ▸ hz)

def grid (m : Nat) : Universe (Point m) where
  names := rows (List.finRange m)
  nodup := rows_nodup (List.nodup_finRange m)
  covers x := List.mem_flatMap.mpr ⟨x.1, List.mem_finRange _,
    List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩⟩

theorem grid_size (m : Nat) : (grid m).names.length = m*m := by
  have len (xs : List (Fin m)) : (rows xs).length = xs.length * m := by
    induction xs with
    | nil => simp [rows]
    | cons x xs ih =>
      simp only [rows, List.flatMap_cons, List.length_append, List.length_map,
        List.length_finRange, List.length_cons, Nat.succ_mul] at *
      omega
  simp [grid, len]

/-- The fibers for p = 0, 1 consist of a pair of consecutive sites
    or a singleton at the edge. No modular wrap is allowed here. -/
def horizontal (p : Nat) (x : Point m) := ((x.1.val+p)/2, x.2.val)
def vertical (p : Nat) (x : Point m) := (x.1.val, (x.2.val+p)/2)

def Nearby (x y : Point m) (k : Nat) :=
  (a x - a y).natAbs + (b x - b y).natAbs ≤ k

private theorem horizontal_bound {p : Nat} {x y : Point m}
    (h : horizontal p x = horizontal p y) : Nearby x y 1 := by
  simp only [horizontal, Prod.mk.injEq, Nearby, a, b] at h ⊢
  omega

private theorem vertical_bound {p : Nat} {x y : Point m}
    (h : vertical p x = vertical p y) : Nearby x y 1 := by
  simp only [vertical, Prod.mk.injEq, Nearby, a, b] at h ⊢
  omega

theorem Nearby.trans {x y z : Point m} {k l : Nat}
    (h : Nearby x y k) (g : Nearby y z l) : Nearby x z (k+l) := by
  unfold Nearby at *
  have hx := Int.natAbs_add_le (a x - a y) (a y - a z)
  have hy := Int.natAbs_add_le (b x - b y) (b y - b z)
  rw [show a x - a y + (a y - a z) = a x - a z by omega] at hx
  rw [show b x - b y + (b y - b z) = b x - b z by omega] at hy
  omega

def Long {X : Type} (f : X → X) := ∀ x y, Reach f x y

private theorem connected {f : Permut (Point m)}
    (h0 : ∀ x y, horizontal 0 x = horizontal 0 y → Reach f.go x y)
    (h1 : ∀ x y, horizontal 1 x = horizontal 1 y → Reach f.go x y)
    (v0 : ∀ x y, vertical 0 x = vertical 0 y → Reach f.go x y)
    (v1 : ∀ x y, vertical 1 x = vertical 1 y → Reach f.go x y) : Long f.go := by
  intro x y
  have hm : 0 < m := Nat.zero_lt_of_lt x.1.isLt
  let o : Fin m := ⟨0, hm⟩
  have h (j : Fin m) (i : Nat) (hi : i < m) : Reach f.go (o,j) (⟨i,hi⟩,j) := by
    induction i with
    | zero => exact Reach.refl _ _
    | succ i ih =>
      apply Reach.trans (ih (by omega))
      by_cases hp : i%2 = 0
      · apply h0
        simp [horizontal]
        omega
      · apply h1
        simp [horizontal]
        omega
  have v (i : Nat) (hi : i < m) : Reach f.go (o,o) (o,⟨i,hi⟩) := by
    induction i with
    | zero => exact Reach.refl _ _
    | succ i ih =>
      apply Reach.trans (ih (by omega))
      by_cases hp : i%2 = 0
      · apply v0
        simp [vertical]
        omega
      · apply v1
        simp [vertical]
        omega
  have all (t : Point m) : Reach f.go (o,o) t :=
    (v t.2.val t.2.isLt).trans (h t.2 t.1.val t.1.isLt)
  exact (Reach.reverse (grid m) (f := f) (all x)).trans (all y)

/-- Four passes work for any starting permutation, even on an even grid. -/
theorem stitch (f : Permut (Point m)) :
    ∃ R : Permut (Point m), Long R.go ∧ Long R.back ∧
      ∀ t, Nearby (R.go t) (f.go t) 4 := by
  obtain ⟨f1, _, d1, h0⟩ := splice_pass (grid m) (horizontal 0) f
  obtain ⟨f2, e2, d2, h1⟩ := splice_pass (grid m) (horizontal 1) f1
  obtain ⟨f3, e3, d3, v0⟩ := splice_pass (grid m) (vertical 0) f2
  obtain ⟨f4, e4, d4, v1⟩ := splice_pass (grid m) (vertical 1) f3
  have all : Long f4.go := connected (f := f4)
    (fun x y p => e4 x y (e3 x y (e2 x y (h0 x y p))))
    (fun x y p => e4 x y (e3 x y (h1 x y p)))
    (fun x y p => e4 x y (v0 x y p)) v1
  refine ⟨f4, all, fun x y => Reach.inverse (grid m) (f := f4) (all x y), ?_⟩
  intro x
  exact (((vertical_bound (d4 x)).trans (vertical_bound (d3 x))).trans
    (horizontal_bound (d2 x))).trans (horizontal_bound (d1 x))

end AffineGrid
