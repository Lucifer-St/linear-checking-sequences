import Std

/- Finite observations of deterministic, possibly partial transitions.
   Within each test, time 0 denotes the FIRST observed endpoint.
   No condition relates this endpoint to an unobserved predecessor. -/
namespace OpenWalk

variable {ι σ C K : Type}

def path (f : ι → ι) (i : ι) : Nat → ι
  | 0 => i
  | t+1 => f (path f i t)

theorem path_add (f : ι → ι) (i : ι) (t u : Nat) :
    path f i (t+u) = path f (path f i t) u := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg f ih

def Windows (names : List ι) (f : ι → ι) (color : ι → K) (r : Nat) : Prop :=
  ∀ i ∈ names, ∀ j ∈ names,
    (∀ u < r, color (path f i u) = color (path f j u)) → i = j

/-- The reference tests start at their first *endpoints*. A plan can
    contain short cycles, repeated visits, or overlapping walks. -/
structure Plan (ι C : Type) where
  first : C → ι
  span : C → Nat

def Plan.pos (P : Plan ι C) (f : ι → ι) (c : C) := path f (P.first c)

structure Covers (P : Plan ι C) (names : List ι) (f : ι → ι) : Prop where
  start : ∀ c, P.first c ∈ names
  hits : ∀ i ∈ names, ∃ c t, t < P.span c ∧ P.pos f c t = i

/-- Only the indicated finite prefixes are read. The last observed state
    need not have an observed outgoing transition. -/
structure Record (P : Plan ι C) (f : ι → ι) (color : ι → K)
    (pool : List σ) (step : σ → Option σ) (report : σ → K)
    (r : Nat) (x : C → Nat → σ) : Prop where
  inside : ∀ c t, t < P.span c + r → x c t ∈ pool
  response : ∀ c t, t < P.span c + r → report (x c t) = color (P.pos f c t)
  next : ∀ c t, t+1 < P.span c + r → step (x c t) = some (x c (t+1))

structure Lock (P : Plan ι C) (names : List ι) (f : ι → ι) (color : ι → K)
    (pool : List σ) (step : σ → Option σ) (report : σ → K)
    (r : Nat) (x : C → Nat → σ) (place : ι → σ) : Prop where
  visits : (names.map place).Perm pool
  injective : ∀ i ∈ names, ∀ j ∈ names, place i = place j → i = j
  label : ∀ i ∈ names, report (place i) = color i
  edge : ∀ i ∈ names, step (place i) = some (place (f i))
  aligned : ∀ c t, t < P.span c + r → x c t = place (P.pos f c t)

variable {P : Plan ι C} {names : List ι} {f : ι → ι} {color : ι → K}
  {pool : List σ} {step : σ → Option σ} {report : σ → K}
  {r : Nat} {x : C → Nat → σ} {place : ι → σ}

private theorem full {xs ys : List σ} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (cap : ys.length ≤ xs.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := by simpa using cap
    rw [e]
  | cons a xs ih =>
    have ha := sub (List.mem_cons_self ..)
    rw [List.nodup_cons] at nd
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨ha, ih nd.2 ?_ ?_⟩
    · intro b hb
      have ne : b ≠ a := fun e => nd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    · rw [List.length_erase]
      simp only [ha, ↓reduceIte]
      simp only [List.length_cons] at cap
      omega

private theorem pos_mem (cover : Covers P names f)
    (stays : ∀ i ∈ names, f i ∈ names) (c : C) (t : Nat) : P.pos f c t ∈ names := by
  induction t with
  | zero => exact cover.start c
  | succ t ih => exact stays _ ih

/-- Equal challenger states at any two positions with a full remaining
    window can only represent the same reference name. Includes the
    first endpoint after each main span. -/
theorem Record.identifies (data : Record P f color pool step report r x)
    (cover : Covers P names f) (stays : ∀ i ∈ names, f i ∈ names)
    (sep : Windows names f color r) {c d : C} {t s : Nat}
    (ht : t ≤ P.span c) (hs : s ≤ P.span d) (eq : x c t = x d s) :
    P.pos f c t = P.pos f d s := by
  have same (u : Nat) (hu : u < r) : x c (t+u) = x d (s+u) := by
    induction u with
    | zero => exact eq
    | succ u ih =>
      have e := data.next c (t+u) (by omega)
      rw [ih (by omega), data.next d (s+u) (by omega)] at e
      exact (Option.some.inj e).symm
  apply sep _ (pos_mem cover stays c t) _ (pos_mem cover stays d s)
  intro u hu
  unfold Plan.pos
  rw [← path_add, ← path_add]
  exact (data.response c (t+u) (by omega)).symm.trans
    ((congrArg report (same u hu)).trans (data.response d (s+u) (by omega)))

/-- Choose one main-span occurrence of each reference name. Separation
    forces these choices to exhaust the state budget. The extra r readings
    then determine every last edge. The fallback only fills the function
    outside the list of names. -/
theorem recover (fallback : ι → σ) (nd : names.Nodup) (cap : pool.length ≤ names.length)
    (positive : 0 < r) (stays : ∀ i ∈ names, f i ∈ names)
    (cover : Covers P names f) (sep : Windows names f color r)
    (data : Record P f color pool step report r x) :
    ∃ place, Lock P names f color pool step report r x place := by
  classical
  have occ (i : ι) (hi : i ∈ names) :
      ∃ y, ∃ c t, t < P.span c ∧ P.pos f c t = i ∧ x c t = y := by
    obtain ⟨c, t, ht, hit⟩ := cover.hits i hi
    exact ⟨_, c, t, ht, hit, rfl⟩
  let q i := if hi : i ∈ names then (occ i hi).choose else fallback i
  have pick (i : ι) (hi : i ∈ names) :
      ∃ c t, t < P.span c ∧ P.pos f c t = i ∧ x c t = q i := by
    simpa only [q, dite_eq_left hi] using (occ i hi).choose_spec
  have injective (i) (hi : i ∈ names) (j) (hj : j ∈ names) (eq : q i = q j) : i = j := by
    obtain ⟨c, t, ht, rfl, left⟩ := pick i hi
    obtain ⟨d, s, hs, rfl, right⟩ := pick j hj
    exact data.identifies cover stays sep (Nat.le_of_lt ht) (Nat.le_of_lt hs)
      (left.trans (eq.trans right.symm))
  have visits : (names.map q).Perm pool := by
    apply full
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun hi hj ne eq => ne (injective _ hi _ hj eq)) nd
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      obtain ⟨c, t, ht, _, e⟩ := pick i hi
      rw [← e]
      exact data.inside c t (by omega)
    · simpa using cap
  have anchor (c) (t) (ht : t ≤ P.span c) : x c t = q (P.pos f c t) := by
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp (visits.symm.subset (data.inside c t (by omega)))
    obtain ⟨d, s, hs, rfl, left⟩ := pick j hj
    rw [data.identifies cover stays sep ht (Nat.le_of_lt hs) (left.trans eq).symm]
    exact eq.symm
  have edge (i) (hi : i ∈ names) : step (q i) = some (q (f i)) := by
    obtain ⟨c, t, ht, rfl, e⟩ := pick i hi
    rw [← e, data.next c t (by omega), anchor c (t+1) ht]
    rfl
  refine ⟨q, visits, injective, ?_, edge, ?_⟩
  · intro i hi
    obtain ⟨c, t, ht, rfl, e⟩ := pick i hi
    rw [← e]
    exact data.response c t (by omega)
  · intro c t ht
    induction t with
    | zero => exact anchor c 0 (Nat.zero_le _)
    | succ t ih =>
      have e := data.next c t ht
      rw [ih (by omega), edge _ (pos_mem cover stays c t)] at e
      exact (Option.some.inj e).symm

theorem Lock.closed (h : Lock P names f color pool step report r x place)
    (positive : 0 < r) (c : C) (lap : P.pos f c (P.span c) = P.first c) :
    x c (P.span c) = x c 0 := by
  rw [h.aligned c (P.span c) (by omega), h.aligned c 0 (by omega), lap]
  rfl

theorem Lock.surjective (h : Lock P names f color pool step report r x place)
    (y : σ) (hy : y ∈ pool) : ∃ i ∈ names, place i = y :=
  List.mem_map.mp (h.visits.symm.subset hy)

/-- A partial step must succeed on every listed state. When f is a
    permutation, the successful targets have exactly the pool's multiplicities. -/
theorem Lock.perm (h : Lock P names f color pool step report r x place)
    (perm : (names.map f).Perm names) : (pool.map step).Perm (pool.map some) := by
  have e : (names.map place).map step = ((names.map f).map place).map some := by
    simp only [List.map_map]
    exact List.map_congr_left h.edge
  exact (h.visits.symm.map step).trans
    (e.symm ▸ ((perm.map place).trans h.visits).map some)

end OpenWalk
