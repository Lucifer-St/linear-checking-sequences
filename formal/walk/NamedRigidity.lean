import AffineEnergy

/- Application to named positions.  I is the identity, α = R⁻¹, β = F.
   The challenger supplies only β' and two color-preserving conjugacies;
   it need not supply integer labels, matchings or zero row sums. -/
namespace AffineEnergy.Named

variable {ι : Type} {names : List ι} {α β β' r s : ι → ι} {p q : ι → Black}

structure System (names : List ι) (α β : ι → ι) (p : ι → Black) : Prop where
  alpha : (names.map α).Perm names
  beta : (names.map β).Perm names
  a : ∀ i ∈ names, nextA (p i) (p (α i))
  b : ∀ i ∈ names, nextB (p i) (p (β i))
  c : ∀ i ∈ names, nextC (p i) (p (α (β i)))

def white (α : ι → ι) (p : ι → Black) (i : ι) : White :=
  ⟨(p i).a, -(p i).b, -2*(p (α i)).c + (p (α i)).color.v⟩

def ZeroRows (names : List ι) (α : ι → ι) (p : ι → Black) : Prop :=
  (∀ i ∈ names, blackSum (p i) = 0) ∧ (∀ i ∈ names, whiteSum (white α p i) = 0)

def Separated (names : List ι) (p : ι → Black) : Prop :=
  ∀ i ∈ names, ∀ j ∈ names, (p i).a = (p j).a → (p i).b = (p j).b → i = j

/-- A bijection of positions on a finite list of distinct names, from
    a competing directed color cycle cover to the reference one. -/
structure WordIso (names : List ι) (p : ι → Black) (ref alt tag : ι → ι) : Prop where
  visits : (names.map tag).Perm names
  color : ∀ i ∈ names, (p (tag i)).color = (p i).color
  next : ∀ i ∈ names, tag (alt i) = ref (tag i)

private theorem stays {f : ι → ι} (h : (names.map f).Perm names)
    {i} (hi : i ∈ names) : f i ∈ names :=
  h.mem_iff.mp (List.mem_map_of_mem hi)

private theorem rearrange {δ : Type} {f : ι → ι} (h : (names.map f).Perm names)
    (u v : ι → δ) (eq : ∀ i ∈ names, u (f i) = v i) :
    (names.map u).Perm (names.map v) := by
  have e : (names.map f).map u = names.map v := by
    rw [List.map_map]
    exact List.map_congr_left eq
  exact e ▸ h.symm.map u

theorem System.pairings (h : System names α β p) :
    Pairings (names.map p) (names.map (white α p)) := by
  constructor <;> simp only [List.map_map, Function.comp_def]
  · exact List.Perm.refl _
  · apply rearrange h.alpha
    intro i hi
    have ha := h.a i hi
    refine Prod.ext ?_ rfl
    change (p (α i)).a + (p (α i)).color.u = 2*(p i).a
    unfold nextA at ha
    omega
  · apply List.Perm.symm
    apply rearrange h.beta
    intro i hi
    have hb := h.b i hi
    have hc := h.c i hi
    simp only [fBlack, fWhite, white, Prod.mk.injEq, nextB, nextC] at hb hc ⊢
    omega

/-- Pull the b and c coordinates back through independently chosen
    witnesses. The names fix the a coordinate and color. -/
def pull (p : ι → Black) (r s : ι → ι) (i : ι) : Black :=
  ⟨(p i).a, (p (r i)).b, (p (s i)).c, (p i).color⟩

theorem pull_system (h : System names α β p) (alt : (names.map β').Perm names)
    (br : WordIso names p β β' r) (cs : WordIso names p (α ∘ β) (α ∘ β') s) :
    System names α β' (pull p r s) := by
  refine ⟨h.alpha, alt, h.a, ?_, ?_⟩
  · intro i hi
    have b := h.b (r i) (stays br.visits hi)
    unfold nextB at b
    rw [← br.next i hi, br.color i hi] at b
    exact b
  · intro i hi
    have c := h.c (s i) (stays cs.visits hi)
    have step := cs.next i hi
    simp only [Function.comp_def] at step
    unfold nextC at c
    rw [← step, cs.color i hi, cs.color _ (stays h.alpha (stays alt hi))] at c
    exact c

theorem pull_views (br : WordIso names p β β' r)
    (cs : WordIso names p (α ∘ β) (α ∘ β') s) :
    SameViews (names.map p) (names.map (pull p r s)) := by
  constructor <;> simp only [List.map_map, Function.comp_def]
  · exact List.Perm.refl _
  · apply rearrange br.visits
    intro i hi
    exact Prod.ext rfl (br.color i hi)
  · apply rearrange cs.visits
    intro i hi
    exact Prod.ext rfl (cs.color i hi)

theorem pull_zero (h : System names α β p) (ref : ZeroRows names α p)
    (alt : (names.map β').Perm names) (br : WordIso names p β β' r)
    (cs : WordIso names p (α ∘ β) (α ∘ β') s) :
    ZeroRows names α (pull p r s) := by
  have equiv (q : ι → Black) :
      Balanced (names.map q) (names.map (white α q)) ↔ ZeroRows names α q := by
    simp only [Balanced, ZeroRows, List.forall_mem_map]
  exact (equiv _).mp (transfer h.pairings (pull_system h alt br cs).pairings
    (pull_views br cs) ((equiv p).mpr ref))

private theorem recurrence (h : System names α β p) (z : ZeroRows names α p)
    (i : ι) (hi : i ∈ names) :
    (p i).b = 2*(p (α i)).b + ((p i).a + 2*(p (α i)).a + (p (α i)).color.v) := by
  have row := z.1 _ (stays h.alpha hi)
  have w := z.2 i hi
  simp only [blackSum, whiteSum, white] at row w
  omega

private theorem destination (h : System names α β p) (z : ZeroRows names α p)
    (i : ι) (hi : i ∈ names) :
    (p (β i)).b = 2*(p i).b - (p i).color.s ∧
    2*((p (β i)).b - (p (β i)).a) = (p i).c + (p i).color.t := by
  have w := z.2 _ (stays h.beta hi)
  have b := h.b i hi
  have c := h.c i hi
  simp only [whiteSum, white, nextB, nextC] at w b c
  omega

/-- The named α order and zero rows recover b by a backward affine
    equation. Recovering c then uses only the black zero sum. -/
theorem recover_rows (h : System names α β p) (z : ZeroRows names α p)
    (h' : System names α β' q) (z' : ZeroRows names α q)
    (agree : ∀ i ∈ names, (p i).a = (q i).a ∧ (p i).color = (q i).color) :
    ∀ i ∈ names, p i = q i := by
  have identity : (names.map id).Perm names := by simp
  have b := affine_unique h.alpha identity 2 (by decide)
    (fun i => (p i).a + 2*(p (α i)).a + (p (α i)).color.v)
    (fun i => (p i).b) (fun i => (q i).b) (recurrence h z) (by
      intro i hi
      have next := agree _ (stays h.alpha hi)
      rw [(agree i hi).1, next.1, next.2]
      exact recurrence h' z' i hi)
  intro i hi
  have a := (agree i hi).1
  have color := (agree i hi).2
  have bi := b i hi
  have c : (p i).c = (q i).c := by
    have row := z.1 i hi
    have row' := z'.1 i hi
    unfold blackSum at row row'
    omega
  change Black.mk (p i).a (p i).b (p i).c (p i).color = q i
  rw [a, bi, c, color]

/-- The two directed color conjugacies force equality at every name.
    Only the reference system has hypotheses on integer coordinates. -/
theorem named_rigidity (h : System names α β p) (ref : ZeroRows names α p)
    (sep : Separated names p) (alt : (names.map β').Perm names)
    (br : WordIso names p β β' r) (cs : WordIso names p (α ∘ β) (α ∘ β') s) :
    ∀ i ∈ names, β i = β' i := by
  have h' := pull_system h alt br cs
  have z' := pull_zero h ref alt br cs
  have eq := recover_rows h ref h' z' (fun _ _ => ⟨rfl, rfl⟩)
  intro i hi
  have x := destination h ref i hi
  have y := destination h' z' i hi
  rw [← eq i hi, ← eq _ (stays alt hi)] at y
  apply sep _ (stays h.beta hi) _ (stays alt hi) <;> omega

end AffineEnergy.Named
