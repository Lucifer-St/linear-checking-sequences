import CarryEnergy

namespace Carry

variable {ι : Type} {X : List ι} {α β f r z : ι → ι} {p : ι → Row}
  {τ : ι → Int} {s : Int}

/- The named order is α. The two bijections of positions go from the
   candidate covers to the reference covers. The named tags k,U,V occur
   only at the target of the second kind of edge. There is no hypothesis
   identifying the candidate's carry τ i with the reference (p i).T. -/
structure Readings (X : List ι) (α β : ι → ι) (p : ι → Row)
    (f : ι → ι) (τ : ι → Int) (r z : ι → ι) : Prop where
  alt : (X.map f).Perm X
  first : (X.map r).Perm X
  second : (X.map z).Perm X
  firstNext : ∀ i ∈ X, r (f i) = β (r i)
  secondNext : ∀ i ∈ X, z (α (f i)) = α (β (z i))
  firstT : ∀ i ∈ X, (p (r i)).T = τ i
  secondT : ∀ i ∈ X, (p (z i)).T = τ i
  target : ∀ i ∈ X, ((p (α (β (z i)))).U, (p (α (β (z i)))).V) =
                     ((p (α (f i))).U, (p (α (f i))).V)
  slope : ∀ i ∈ X, (p (α (β (z i)))).k = (p (α (f i))).k

/-- Every position of a closed cover is a target, including a loop. -/
theorem Readings.source (m : Readings X α β p f τ r z) (ha : (X.map α).Perm X)
    (i : ι) (hi : i ∈ X) :
    (p (z i)).U = (p i).U ∧ (p (z i)).V = (p i).V := by
  have visit := (m.alt.map α).trans ha
  rw [List.map_map] at visit
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp (visit.mem_iff.mpr hi)
  change α (f j) = i at eq
  rw [← eq, m.secondNext j hj]
  exact Prod.mk.inj (m.target j hj)

def pull (p : ι → Row) (τ : ι → Int) (r z : ι → ι) (i : ι) : Row :=
  ⟨(p i).a, (p (r i)).b, (p (z i)).c, (p i).U, (p i).V, τ i, (p i).k⟩

theorem pull_system (h : System X α β p) (m : Readings X α β p f τ r z) :
    System X α f (pull p τ r z) := by
  refine ⟨h.alpha, m.alt, h.a, ?_, ?_⟩
  · intro i hi
    simp only [pull, m.firstNext i hi]
    exact h.b (r i) (inside m.first hi)
  · intro i hi
    have step := h.c (z i) (inside m.second hi)
    unfold whiteC at step
    rw [m.secondT i hi, (Prod.mk.inj (m.target i hi)).2, m.slope i hi] at step
    simp only [whiteC, pull, m.secondNext i hi]
    exact step

theorem energy_eq (h : System X α β p) (m : Readings X α β p f τ r z) :
    energy X α p = energy X α (pull p τ r z) := by
  have B := reindex m.first (fun i => scoreB (p i)) (fun i => scoreB (pull p τ r z i)) (by
    intro i hi
    simp only [scoreB, pull, m.firstT i hi])
  have S := reindex m.second (fun i => scoreS (p i)) (fun i => scoreS (pull p τ r z i)) (by
    intro i hi
    simp only [scoreS, pull, m.secondT i hi, (m.source h.alpha i hi).1])
  rw [decompose h, decompose (pull_system h m), B, S]
  rfl

theorem transfer (h : System X α β p) (m : Readings X α β p f τ r z)
    (zero : Balanced X α p) : Balanced X α (pull p τ r z) := by
  rw [← energy_zero_iff, ← energy_eq h m]
  exact (energy_zero_iff X α p).mpr zero

/- On the reference alone, write U and V at α i, so that R (α i) = i.
   No inverse function on points outside the list is needed. -/
structure Reference (X : List ι) (α β : ι → ι) (p : ι → Row) (s : Int) : Prop where
  alpha : (X.map α).Perm X
  beta : (X.map β).Perm X
  black : ∀ i ∈ X, (p i).c = -(p i).a - (p i).b
  u : ∀ i ∈ X, (p (α i)).U = (p (α i)).k*(p i).a - (p (α i)).a
  v : ∀ i ∈ X, (p (α i)).V = (p i).b - (p i).a + (p (α i)).k*(p (α i)).c
  fixedB : ∀ i ∈ X, (p (β i)).b = (p i).b
  shift : ∀ i ∈ X, (p (β i)).a = (p i).a + 2*(p i).b - (p i).T
  rangeA : ∀ i ∈ X, 0 ≤ (p i).a ∧ (p i).a < 2*s
  binary : ∀ i ∈ X, (p i).T = 0 ∨ (p i).T = 2*s
  separate : ∀ i ∈ X, ∀ j ∈ X, (p i).a = (p j).a → (p i).b = (p j).b → i = j
  small : ∀ i ∈ X, (p i).k = 1 ∨ (p i).k = 2
  cycles : Marked X α (fun i => (p i).k) ∨ OneOrbit X α

theorem Reference.white (h : Reference X α β p s) (i : ι) (hi : i ∈ X) :
    whiteC α p i = (p i).b - (p i).a := by
  rw [whiteC, h.v i hi]
  omega

theorem Reference.system (h : Reference X α β p s) : System X α β p := by
  refine ⟨h.alpha, h.beta, ?_, h.fixedB, ?_⟩
  · intro i hi
    rw [h.u i hi]
    omega
  · intro i hi
    rw [h.white _ (inside h.beta hi), h.fixedB i hi, h.shift i hi, h.black i hi]
    omega

theorem Reference.balanced (h : Reference X α β p s) : Balanced X α p := by
  constructor
  · intro i hi
    rw [blackSum, h.black i hi]
    omega
  · intro i hi
    rw [whiteSum, h.white i hi]
    omega

private theorem total_sub (X : List ι) (g h : ι → Int) :
    total X (fun i => g i - h i) = total X g - total X h := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Along α the b discrepancy is unchanged or doubles backwards.
    The two zero-sum identities have the same a, k and V at each name. -/
theorem recover {q : ι → Row} (ha : (X.map α).Perm X)
    (small : ∀ i ∈ X, (p i).k = 1 ∨ (p i).k = 2)
    (cycles : Marked X α (fun i => (p i).k) ∨ OneOrbit X α)
    (sum : total X (fun i => (p i).b) = total X (fun i => (q i).b))
    (zero : Balanced X α p) (zero' : Balanced X α q)
    (agree : ∀ i ∈ X, (p i).a = (q i).a ∧ (p i).V = (q i).V ∧ (p i).k = (q i).k) :
    ∀ i ∈ X, (p i).b = (q i).b ∧ (p i).c = (q i).c := by
  have diff : ∀ i ∈ X, (p i).b - (q i).b = (p (α i)).k*((p (α i)).b - (q (α i)).b) := by
    intro i hi
    have hj := inside ha hi
    have a := agree i hi
    have next := agree _ hj
    have b := zero.1 _ hj
    have b' := zero'.1 _ hj
    have w := zero.2 i hi
    have w' := zero'.2 i hi
    unfold blackSum at b b'
    simp only [whiteSum, whiteC] at w w'
    rw [← next.2.2] at w'
    rcases small _ hj with hk | hk <;> rw [hk] at w w' ⊢ <;> omega
  have result := doubling_zero ha (fun i => (p i).k) (fun i => (p i).b - (q i).b)
    small (cycles.imp_right fun h => ⟨h, by
      rw [total_sub X (fun i => (p i).b) (fun i => (q i).b), sum, Int.sub_self]⟩) diff
  intro i hi
  have eq := result i hi
  have a := agree i hi
  have b := zero.1 i hi
  have b' := zero'.1 i hi
  unfold blackSum at b b'
  omega

/-- No knowledge of the carry at the original name is needed for the
    candidate destination equations. -/
theorem destination (h : Reference X α β p s) (m : Readings X α β p f τ r z)
    (i : ι) (hi : i ∈ X) :
    (p (f i)).b = (p i).b ∧ (p (f i)).a = (p i).a + 2*(p i).b - τ i := by
  have zero := transfer h.system m h.balanced
  have sum := reindex m.first (fun i => (p i).b)
    (fun i => (pull p τ r z i).b) (fun _ _ => rfl)
  have coords := recover h.alpha h.small h.cycles sum h.balanced zero (fun _ _ => ⟨rfl, rfl, rfl⟩)
  have alt := pull_system h.system m
  have hj := inside m.alt hi
  have b := alt.b i hi
  have c := alt.c i hi
  have w := zero.2 _ hj
  rw [← (coords _ hj).1, ← (coords i hi).1] at b
  rw [← (coords i hi).2, h.black i hi] at c
  rw [whiteSum, c, ← (coords _ hj).1] at w
  change (p (f i)).a - (p (f i)).b + (-(p i).a - (p i).b + τ i) = 0 at w
  omega

/-- Both possible carries have the same residue modulo 2s. The
    half-open interval contains at most one of the two destinations. -/
theorem recover_carry (h : Reference X α β p s) (m : Readings X α β p f τ r z)
    (i : ι) (hi : i ∈ X) : τ i = (p i).T := by
  have cand := h.binary _ (inside m.first hi)
  rw [m.firstT i hi] at cand
  have ref := h.binary i hi
  have ar := h.rangeA _ (inside h.beta hi)
  have ac := h.rangeA _ (inside m.alt hi)
  have x := h.shift i hi
  have y := (destination h m i hi).2
  omega

/-- A candidate need only provide the two independently matched
    readings. Its integer coordinates and the named carries are derived. -/
theorem named_rigidity (h : Reference X α β p s) (m : Readings X α β p f τ r z) :
    ∀ i ∈ X, f i = β i := by
  intro i hi
  have d := destination h m i hi
  rw [recover_carry h m i hi] at d
  exact h.separate _ (inside m.alt hi) _ (inside h.beta hi)
    (d.2.trans (h.shift i hi).symm) (d.1.trans (h.fixedB i hi).symm)

end Carry
