import Std

/- A finite permutation can be made transitive by swapping pairs of
   outputs. Each pass preserves a prescribed key, hence bounds movement
   when the key classes are small. -/
namespace AffineGrid

structure Permut (X : Type) where
  go : X → X
  back : X → X
  left : ∀ x, back (go x) = x
  right : ∀ x, go (back x) = x

structure Universe (X : Type) where
  names : List X
  nodup : names.Nodup
  covers : ∀ x, x ∈ names

variable {X Y : Type}
def Permut.inverse (f : Permut X) : Permut X := ⟨f.back, f.go, f.right, f.left⟩

theorem Permut.maps (f : Permut X) (s : Universe X) :
    (s.names.map f.go).Perm s.names := by
  classical
  have nodup : (s.names.map f.go).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ s.nodup
    intro x y ne h
    exact ne (by rw [← f.left x, h, f.left])
  apply List.perm_iff_count.mpr
  intro y
  have mem : y ∈ s.names.map f.go :=
    List.mem_map.mpr ⟨f.back y, s.covers _, f.right y⟩
  simp only [nodup.count, s.nodup.count, mem, s.covers, ite_true]

/-- Directed reflexive transitive closure in its induction form. -/
def Reach (f : X → X) (x y : X) : Prop :=
  ∀ P : X → Prop, P x → (∀ t, P t → P (f t)) → P y

theorem Reach.refl (f : X → X) (x : X) : Reach f x x := fun _ h _ => h

theorem Reach.next {f : X → X} {x y : X} (h : Reach f x y) :
    Reach f x (f y) := fun P hx step => step y (h P hx step)

theorem Reach.trans {f : X → X} {x y z : X}
    (h : Reach f x y) (k : Reach f y z) :
    Reach f x z := fun P hx step => k P (h P hx step) step

/-- A forward-closed subset of a finite permutation is backward-closed.
    Compare the sizes of the two filtered name lists. -/
theorem closed_back (s : Universe X) (f : Permut X) (P : X → Prop)
    (step : ∀ x, P x → P (f.go x)) (x : X) (h : P (f.go x)) : P x := by
  classical
  let p := fun t => decide (P t)
  have eq : (s.names.filter (p ∘ f.go)).filter p = s.names.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro t _
    by_cases ht : P t
    · simp [p, ht, step t ht]
    · simp [p, ht]
  have len := ((f.maps s).filter p).length_eq
  rw [List.filter_map, List.length_map] at len
  have sub : (s.names.filter p).Sublist (s.names.filter (p ∘ f.go)) := by
    rw [← eq]
    exact List.filter_sublist
  have same := sub.eq_of_length len.symm
  have mem : x ∈ s.names.filter (p ∘ f.go) := by simp [p, s.covers, h]
  rw [← same] at mem
  simpa [p, s.covers] using mem

theorem Reach.reverse (s : Universe X) {f : Permut X} {x y : X}
    (h : Reach f.go x y) : Reach f.go y x := by
  intro P hy step
  apply Classical.byContradiction
  intro hn
  exact (h (fun t => ¬P t) hn (fun t ht hu => ht (closed_back s f P step t hu))) hy

theorem Reach.inverse (s : Universe X) {f : Permut X} {x y : X}
    (h : Reach f.go x y) : Reach f.back x y := by
  intro P hx step
  apply h P hx
  intro t ht
  exact closed_back s f.inverse P step (f.go t) (by simpa [Permut.inverse, f.left] using ht)

section
variable [DecidableEq X]

def exchange (x y z : X) := if z = x then y else if z = y then x else z

theorem exchange_twice (x y z : X) : exchange x y (exchange x y z) = z := by
  unfold exchange
  split <;> split <;> grind

def splice (f : Permut X) (x y : X) : Permut X where
  go t := exchange x y (f.go t)
  back t := f.back (exchange x y t)
  left t := by rw [exchange_twice, f.left]
  right t := by rw [f.right, exchange_twice]

/-- Left composition joins two different directed cycles. If the new
    orbit did not reach y, its intersection with the old orbit of x
    would be closed for f and so contain the old predecessor of x. -/
theorem splice_joins (s : Universe X) (f : Permut X) {x y : X}
    (disjoint : ¬Reach f.go x y) : Reach (splice f x y).go x y := by
  apply Classical.byContradiction
  intro hn
  let g := splice f x y
  let P := fun t => Reach f.go x t ∧ Reach g.go x t
  have step : ∀ t, P t → P (f.go t) := by
    intro t ht
    refine ⟨ht.1.next, ?_⟩
    have next := ht.2.next
    by_cases hx : f.go t = x
    · exact False.elim (hn (by simpa [g, splice, exchange, hx] using next))
    have hy : f.go t ≠ y := fun eq => disjoint (eq ▸ ht.1.next)
    simpa [g, splice, exchange, hx, hy] using next
  have hp : P x := ⟨Reach.refl _ _, Reach.refl _ _⟩
  have pred := closed_back s f P step (f.back x) (by rw [f.right]; exact hp)
  exact hn (by simpa [g, splice, exchange, f.right] using pred.2.next)

def Extends (f g : Permut X) := ∀ x y, Reach f.go x y → Reach g.go x y

theorem splice_preserves (s : Universe X) (f : Permut X) {x y : X}
    (disjoint : ¬Reach f.go x y) : Extends f (splice f x y) := by
  let g := splice f x y
  have join : Reach g.go x y := splice_joins s f disjoint
  have symm := Reach.reverse s (f := g) join
  intro z t h
  apply h (Reach g.go z) (Reach.refl _ _)
  intro w hw
  have hn := hw.next
  by_cases hx : f.go w = x
  · rw [hx]
    exact Reach.trans (by simpa [g, splice, exchange, hx] using hn) symm
  by_cases hy : f.go w = y
  · rw [hy]
    have hne : y ≠ x := hy ▸ hx
    exact Reach.trans (by simpa [g, splice, exchange, hy, hne] using hn) join
  simpa [g, splice, exchange, hx, hy] using hn

end

private theorem scan (s : Universe X) (key : X → Y) (edges : List (X × X))
    (f : Permut X) :
    ∃ g : Permut X, Extends f g ∧ (∀ t, key (g.go t) = key (f.go t)) ∧
      ∀ e ∈ edges, key e.1 = key e.2 → Reach g.go e.1 e.2 := by
  classical
  induction edges generalizing f with
  | nil => exact ⟨f, fun _ _ h => h, fun _ => rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨g, ext, moves, prior⟩ := ih f
    by_cases h : key e.1 = key e.2 ∧ ¬Reach g.go e.1 e.2
    · let next := splice g e.1 e.2
      have mono : Extends g next := splice_preserves s g h.2
      refine ⟨next, fun x y p => mono x y (ext x y p), ?_, ?_⟩
      · intro t
        rw [← moves]
        change key (exchange _ _ _) = _
        unfold exchange
        split <;> grind
      · intro d mem eq
        rcases List.mem_cons.mp mem with rfl | mem
        · exact splice_joins s g h.2
        · exact mono _ _ (prior d mem eq)
    · refine ⟨g, ext, moves, ?_⟩
      intro d mem eq
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Classical.byContradiction (fun hn => h ⟨eq, hn⟩)
      · exact prior d mem eq

/-- One pass makes every key class lie in a single cycle without
    separating previously joined vertices or changing any output key. -/
theorem splice_pass (s : Universe X) (key : X → Y) (f : Permut X) :
    ∃ g : Permut X, Extends f g ∧ (∀ t, key (g.go t) = key (f.go t)) ∧
      ∀ x y, key x = key y → Reach g.go x y := by
  obtain ⟨g, ext, move, joined⟩ :=
    scan s key (s.names.flatMap fun x => s.names.map (fun y => (x,y))) f
  refine ⟨g, ext, move, ?_⟩
  intro x y eq
  exact joined (x,y) (List.mem_flatMap.mpr
    ⟨x, s.covers _, List.mem_map.mpr ⟨y, s.covers _, rfl⟩⟩) eq

end AffineGrid
