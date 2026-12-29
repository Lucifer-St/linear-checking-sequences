import GridTheorem

namespace AffineGrid

variable {X Y : Type}

theorem single_tour (s : Universe X) (f : Permut X) (long : Long f.go)
    (pos : 0 < s.names.length) : ∃ xs, xs.Perm s.names ∧ xs.map f.go = rotate xs := by
  obtain ⟨tours, visit, step⟩ := cycles_exist (f.maps s)
  cases tours with
  | nil =>
    have len := visit.length_eq
    simp at len
    omega
  | cons xs tours =>
    obtain ⟨ne, next⟩ := step xs (by simp)
    rw [List.flatten_cons] at visit
    have covers (y : X) : y ∈ xs := by
      cases xs with
      | nil => contradiction
      | cons x xs =>
        apply long x y (fun t => t ∈ x :: xs) (by simp)
        intro z hz
        have h : f.go z ∈ (x :: xs).map f.go := List.mem_map_of_mem hz
        rw [next] at h
        exact (List.perm_append_singleton _ _).mem_iff.mp h
    have disj := (List.nodup_append.mp (visit.nodup_iff.mpr s.nodup)).2.2
    have empty : tours.flatten = [] := by
      cases eq : tours.flatten with
      | nil => rfl
      | cons y ys => exact False.elim (disj y (covers y) y (by rw [eq]; simp) rfl)
    rw [empty, List.append_nil] at visit
    exact ⟨xs, visit, next⟩

/-- A bijection from the prescribed names to the grid names. -/
structure Renaming (s : Universe X) (t : Universe Y) where
  label : X → Y
  undo : Y → X
  left : ∀ x, undo (label x) = x
  right : ∀ y, label (undo y) = y
  visit : (s.names.map label).Perm t.names

theorem align_cycles {s : Universe X} {t : Universe Y}
    {f : Permut X} {g : Permut Y}
    (lf : Long f.go) (lg : Long g.go) (same : s.names.length = t.names.length)
    (pos : 0 < s.names.length) :
    ∃ e : Renaming s t, ∀ x, e.label (f.go x) = g.go (e.label x) := by
  obtain ⟨xs, vx, sx⟩ := single_tour s f lf pos
  obtain ⟨ys, vy, sy⟩ := single_tour t g lg (by omega)
  have len := vx.length_eq.trans (same.trans vy.length_eq.symm)
  have hx : 0 < xs.length := by rw [vx.length_eq]; exact pos
  have hy : 0 < ys.length := by omega
  obtain ⟨label, lab⟩ := relabel (fun _ => ys[0]) (vx.nodup_iff.mpr s.nodup) len
  obtain ⟨undo, und⟩ := relabel (fun _ => xs[0]) (vy.nodup_iff.mpr t.nodup) len.symm
  have visit : (s.names.map label).Perm t.names := by
    have h := vx.symm.map label
    rw [lab] at h
    exact h.trans vy
  have left (x) : undo (label x) = x := by
    have eq : xs.map (undo ∘ label) = xs.map id := by
      rw [← List.map_map, lab, und, List.map_id]
    exact List.map_inj_left.mp eq x (vx.mem_iff.mpr (s.covers x))
  have right (y) : label (undo y) = y := by
    have eq : ys.map (label ∘ undo) = ys.map id := by
      rw [← List.map_map, und, lab, List.map_id]
    exact List.map_inj_left.mp eq y (vy.mem_iff.mpr (t.covers y))
  refine ⟨⟨label, undo, left, right, visit⟩, ?_⟩
  intro x
  have eq : xs.map (label ∘ f.go) = xs.map (g.go ∘ label) := by
    rw [← List.map_map, ← List.map_map, sx, rotate_map, lab, sy]
  exact List.map_inj_left.mp eq x (vx.mem_iff.mpr (s.covers x))

namespace Renaming

variable {s : Universe X} {t : Universe Y} (e : Renaming s t)

def pull (f : Permut Y) : Permut X where
  go x := e.undo (f.go (e.label x))
  back x := e.undo (f.back (e.label x))
  left x := by rw [e.right, f.left, e.left]
  right x := by rw [e.right, f.right, e.left]

def push (g : X → X) (y : Y) := e.label (g (e.undo y))

theorem push_perm {g : X → X} (p : (s.names.map g).Perm s.names) :
    (t.names.map (e.push g)).Perm t.names := by
  have h := e.visit.symm.map (e.push g)
  have h' := p.map e.label
  simp only [List.map_map, Function.comp_def, push, e.left] at h h'
  exact h.trans (h'.trans e.visit)

theorem move_tours {f : X → X} {g : Y → Y} {tours : List (List X)}
    (old : Cycles s.names f tours) (eq : ∀ x, e.label (f x) = g (e.label x)) :
    Cycles t.names g (tours.map (List.map e.label)) := by
  constructor
  · rw [← List.map_flatten]
    exact (old.covers.map e.label).trans e.visit
  · intro ys hy
    obtain ⟨xs, h, rfl⟩ := List.mem_map.mp hy
    obtain ⟨ne, step⟩ := old.follows xs h
    refine ⟨fun hn => ne (List.map_eq_nil_iff.mp hn), ?_⟩
    rw [← rotate_map, ← step, List.map_map, List.map_map]
    exact List.map_congr_left (fun x _ => (eq x).symm)

theorem move_reading {C : Type} {c : Y → C} {f g : X → X} {f' g' : Y → Y}
    (h : SameReading s.names (c ∘ e.label) f g)
    (hf : ∀ x, e.label (f x) = f' (e.label x))
    (hg : ∀ x, e.label (g x) = g' (e.label x)) : SameReading t.names c f' g' := by
  obtain ⟨src, dst, left, right, same⟩ := h
  refine ⟨_, _, e.move_tours left hg, e.move_tours right hf, ?_⟩
  simpa only [List.map_map, Function.comp_def] using same

theorem move_windows {C : Type} {c : Y → C} {f : X → X} {g : Y → Y} {r : Nat}
    (h : Resolves c g r) (eq : ∀ x, e.label (f x) = g (e.label x)) :
    Resolves (c ∘ e.label) f r := by
  intro x y obs
  have he : e.label x = e.label y := by
    apply h
    clear h
    induction r generalizing x y with
    | zero => trivial
    | succ r ih =>
      refine ⟨obs.1, ?_⟩
      rw [← eq x, ← eq y]
      exact ih _ _ obs.2
  rw [← e.left x, he, e.left]

end Renaming

/-- The full theorem for a prescribed cycle on any m² distinct names.
    The window condition is required for all k at once. -/
theorem prescribed_grid {m : Nat} (odd : m % 2 = 1) (s : Universe X)
    (size : s.names.length = m*m) (α : Permut X) (long : Long α.go) :
    ∃ (β : Permut X) (color : X → Fin 4100),
      Identifies s α.go β.go color ∧
      ∀ k : Nat, m ≤ 2^k →
        Resolves color α.go (k+1) ∧ Resolves color β.go (k+1) ∧
        Resolves color (α.go ∘ β.go) (k+1) := by
  obtain ⟨card, a0, b0, c, single, identifies, windows⟩ := grid_theorem odd
  have pos : 0 < s.names.length := by
    rw [size]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨e, ha⟩ := align_cycles long single (size.trans card.symm) pos
  have hb (x) : e.label ((e.pull b0).go x) = b0.go (e.label x) := e.right _
  have hs (x) : e.label ((α.go ∘ (e.pull b0).go) x) = (a0.go ∘ b0.go) (e.label x) := by
    simp only [Function.comp_apply, ha, hb]
  refine ⟨e.pull b0, c ∘ e.label, ?_, ?_⟩
  · intro alt perm obsB obsS
    have hf (x) : e.label (alt x) = e.push alt (e.label x) := by simp [Renaming.push, e.left]
    have hg (x) : e.label ((α.go ∘ alt) x) = (a0.go ∘ e.push alt) (e.label x) := by
      simp only [Function.comp_apply, ha, ← hf]
    have unique := identifies (e.push alt) (e.push_perm perm)
      (e.move_reading obsB hb hf) (e.move_reading obsS hs hg)
    funext x
    change alt x = e.undo (b0.go (e.label x))
    rw [← unique, ← hf, e.left]
  · intro k wide
    obtain ⟨wa, wb, ws⟩ := windows k wide
    exact ⟨e.move_windows wa ha, e.move_windows wb hb, e.move_windows ws hs⟩

/-- For m ≥ 2, the ceiling base-two logarithm is floor(log₂(m-1))+1. -/
theorem ceiling_iff {m k : Nat} (hm : 2 ≤ m) :
    (m-1).log2 + 1 ≤ k ↔ m ≤ 2^k := by
  rw [Nat.add_one_le_iff, Nat.log2_lt (by omega)]
  omega

end AffineGrid
