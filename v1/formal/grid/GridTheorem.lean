import GridPalette
import GridWords

namespace AffineGrid
open AffineEnergy AffineEnergy.Named

variable {m : Nat}

theorem decoded_windows {X C D : Type} {color : X → C} {p : X → D} {decode : C → D}
    {f : X → X} {r : Nat} (eq : ∀ x, decode (color x) = p x)
    (h : Resolves p f r) : Resolves color f r := by
  intro x y obs
  apply h x y
  clear h
  induction r generalizing x y with
  | zero => trivial
  | succ r ih =>
    refine ⟨?_, ih _ _ obs.2⟩
    rw [← eq x, ← eq y, obs.1]

theorem grid_energy (R F : Permut (Point m)) :
    let names := (grid m).names
    let p := row R.go F.go
    energy (names.map p) (names.map (white R.back p)) = 0 := by
  apply (energy_zero_iff _ _).mpr
  simpa only [Balanced, ZeroRows, List.forall_mem_map] using
    zero_rows (grid m).names F.go R.right

/-- The two independent position bijections are enough for uniqueness.
    Neither the competing permutation nor the tags need coordinates. -/
theorem grid_rigid (R F : Permut (Point m)) {C : Type} {color : Point m → C}
    {decode : C → Color} (eq : ∀ x, decode (color x) = paint R.go F.go x)
    (alt : Point m → Point m) (perm : ((grid m).names.map alt).Perm (grid m).names)
    (obsB : Conjugate (grid m).names color F.go alt)
    (obsS : Conjugate (grid m).names color (R.back ∘ F.go) (R.back ∘ alt)) :
    alt = F.go := by
  let p := row R.go F.go
  obtain ⟨r, hr⟩ := obsB.wordIso (p := p) eq
  obtain ⟨s, hs⟩ := obsS.wordIso (p := p) eq
  have sys := row_system R.right (R.inverse.maps (grid m)) (F.maps (grid m))
  have rigid := named_rigidity sys (zero_rows _ _ R.right) (row_separated _ _ _) perm hr hs
  funext i
  exact (rigid i ((grid m).covers i)).symm

def Identifies {X : Type} (s : Universe X) (α β : X → X) (color : X → Fin 4100) : Prop :=
  ∀ alt : X → X, (s.names.map alt).Perm s.names →
    SameReading s.names color β alt →
    SameReading s.names color (α ∘ β) (α ∘ alt) → alt = β

/-- For every odd m (including 1), the named set is the entire m-by-m
    grid. A single alpha cycle and a 4100-symbol coloring determine beta
    from the two directed readings. The same construction works for all
    admissible window lengths at once. -/
theorem grid_theorem (odd : m % 2 = 1) :
    (grid m).names.length = m*m ∧
    ∃ (α β : Permut (Point m)) (color : Point m → Fin 4100),
      Long α.go ∧ Identifies (grid m) α.go β.go color ∧
      ∀ k : Nat, m ≤ 2^k →
        Resolves color α.go (k+1) ∧ Resolves color β.go (k+1) ∧
        Resolves color (α.go ∘ β.go) (k+1) := by
  obtain ⟨R, _, single, near⟩ := stitch (baseR odd)
  let F := baseF odd
  have cover := palette_covers odd R.go near
  let color := fun x => Classical.choose (cover x)
  have eq (x) : palette m (color x) = paint R.go F.go x := Classical.choose_spec (cover x)
  refine ⟨grid_size m, R.inverse, F, color, single, ?_, ?_⟩
  · intro alt perm obsB obsS
    exact grid_rigid R F eq alt perm
      (obsB.conjugate (grid m).nodup) (obsS.conjugate (grid m).nodup)
  · intro k wide
    obtain ⟨wa, wb, ws⟩ := all_windows R.right F.go odd wide
    exact ⟨decoded_windows eq wa, decoded_windows eq wb, decoded_windows eq ws⟩

end AffineGrid
