import HubSegments

/- Schedules are subwords of one fixed input word, with arbitrary
   connectors. Every prefix begins at the actual root. -/
namespace OpenWalk.Sparse

variable {ι U V C : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {L : Layers M ι Empty} {D : Layout L} {d p : Nat} {a : Layer d p}
  {w : List Bool} {long : Bool}

/-- Prefixes indexed by the number of completed segments.  There is no
    assertion about the competitor or its arrival at a representative. -/
def Runs (D : Layout L) (w : List Bool) (a : Layer d p) (long : Bool) : Prop :=
  ∃ (C : Type) (P : Plan ι C) (r : Nat) (lead : C → Nat → List Bool),
    0 < r ∧ Covers P L.names (L.action long) ∧
    Windows L.names (L.action long) (ink L.p) r ∧
    (∀ c, M.after M.root (lead c 0) = D.start (P.first c)) ∧
    (∀ c t, t < P.span c + r →
      lead c (t+1) = lead c t ++ segment D a long (P.pos (L.action long) c t)) ∧
    (∀ c t, t < P.span c + r → List.IsPrefix (lead c (t+1)) w)

def Sources (D : Layout L) (N : Machine V) (q : U → V) (a : Layer d p) (long : Bool) : Prop :=
  ∀ i ∈ L.names, N.out (q (D.start i)) (segment D a long i) =
                  M.out (D.start i) (segment D a long i)

/-- Once the action is known, the r-color window at any main-span
    endpoint forces its actual name. -/
theorem name_at {P : Plan ι C} {r : Nat} {x : C → Nat → ι}
    {f : ι → ι} {g : ι → Option ι} {names : List ι} {K : Type} {color : ι → K}
    (sep : Windows names f color r)
    (data : Record P f color names g color r x)
    (forced : ∀ i ∈ names, g i = some (f i))
    {c : C} {t : Nat} (ht : t < P.span c) (inside : P.pos f c t ∈ names) (hr : 0 < r) :
    x c t = P.pos f c t := by
  have steps (u : Nat) (hu : u < r) : path f (x c t) u = x c (t+u) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have eq := data.next c (t+u) (by omega)
      rw [forced _ (data.inside c _ (by omega))] at eq
      rw [path, ih (by omega)]
      exact Option.some.inj eq
  apply sep _ (data.inside c t (by omega)) _ inside
  intro u hu
  rw [steps u hu, data.response _ _ (by omega)]
  exact congrArg color (path_add f (P.first c) t u)

/-- Read both the open record and its source observations.  Successive
    macro steps are deterministic because the preceding endpoint code
    fixes the input up through the final 1, for either test. -/
theorem Runs.decode (runs : Runs D w a long) (A : Scheme D d p) (z : ZeroIso M N q)
    (same : N.out N.root w = M.out M.root w) :
    Observed L.names L.p (L.action long) (fun i => (trial D N q a i).map (L.extra long)) ∧
    ((∀ i ∈ L.names, trial D N q a i = some (L.β i)) → Sources D N q a long) := by
  classical
  obtain ⟨C, P, r, lead, positive, cover, sep, start, extend, included⟩ := runs
  let f := L.action long
  let y c t := N.after N.root (lead c t)
  have inside (c) (t) : P.pos f c t ∈ L.names := by
    induction t with
    | zero => exact cover.start c
    | succ t ih => exact L.extra_mem long (L.beta_mem ih)
  have ref (c) (t) (ht : t ≤ P.span c + r) :
      M.after M.root (lead c t) = D.start (P.pos f c t) := by
    induction t with
    | zero => exact start c
    | succ t ih =>
      rw [extend c t ht, Machine.after_append, ih (by omega), A.advance a long (inside c t)]
      rfl
  have piece (c) (t) (ht : t < P.span c + r) :
      N.out (y c t) (segment D a long (P.pos f c t)) =
        M.out (D.start (P.pos f c t)) (segment D a long (P.pos f c t)) := by
    obtain ⟨tail, eq⟩ := included c t ht
    have obs := same
    rw [← eq] at obs
    have initial := (split_out obs).1
    rw [extend c t ht] at initial
    rw [← ref c t (by omega)]
    exact (split_out initial).2
  have readAt (c) (t) (ht : t < P.span c + r) :
      ∃ k ∈ L.names, target D N a (P.pos f c t) (y c t) = q (L.entry k) ∧
        y c (t+1) = q (D.start (L.extra long k)) ∧
        D.code (L.extra long k) = D.code (f (P.pos f c t)) := by
    unfold y
    rw [extend c t ht, Machine.after_append]
    exact A.read z a long (inside c t) (piece c t ht)
  let k c t := if ht : t < P.span c + r then (readAt c t ht).choose else P.first c
  let x c t := L.extra long (k c t)
  have spec (c) (t) (ht : t < P.span c + r) :
      k c t ∈ L.names ∧ target D N a (P.pos f c t) (y c t) = q (L.entry (k c t)) ∧
        y c (t+1) = q (D.start (x c t)) ∧ D.code (x c t) = D.code (f (P.pos f c t)) := by
    simpa only [x, k, dite_eq_left ht] using (readAt c t ht).choose_spec
  have mem (c) (t) (ht : t < P.span c + r) : x c t ∈ L.names :=
    L.extra_mem long (spec c t ht).1
  let g i := (trial D N q a i).map (L.extra long)
  have data : Record (P.shift f) f (ink L.p) L.names g (ink L.p) r x := by
    refine ⟨mem, ?_, ?_⟩
    · intro c t ht
      rw [Plan.shift_pos]
      exact (D.info _ (mem c t ht) _ (inside c (t+1)) (spec c t ht).2.2.2).1
    · intro c t ht
      change t+1 < P.span c+r at ht
      have now := spec c t (by omega)
      have later := spec c (t+1) ht
      have eq := front_eq a (mem c t (by omega)) (inside c (t+1)) now.2.2.2
      have hit : trial D N q a (x c t) = some (k c (t+1)) := by
        apply (trial_eq z a).mpr
        refine ⟨later.1, ?_⟩
        rw [← now.2.2.1, target, eq]
        exact later.2.1
      unfold g
      rw [hit, Option.map_some]
  have shifted := cover.shift (L.action_perm long)
  refine ⟨⟨C, P.shift f, r, x, positive, shifted, sep, data⟩, ?_⟩
  intro forced i hi
  obtain ⟨c, t, ht, eq⟩ := shifted.hits i hi
  change t < P.span c at ht
  have known (u) (hu : u ∈ L.names) : g u = some (f u) := by
    unfold g
    rw [forced u hu, Option.map_some]
    rfl
  have name := name_at sep data known ht (eq.symm ▸ hi) positive
  rw [Plan.shift_pos] at eq
  change P.pos f c (t+1) = i at eq
  have obs := piece c (t+1) (by omega)
  rw [(spec c t (by omega)).2.2.1, name, Plan.shift_pos] at obs
  change N.out (q (D.start (P.pos f c (t+1)))) _ = _ at obs
  rw [eq] at obs
  exact obs

/-- The basic endpoints determine the named final jumps via both runs.
    In particular the named source observations are derived, even if the
    first challenger position of every run was misaligned. -/
theorem recover_layer (A : Scheme D d p) (z : ZeroIso M N q)
    (same : N.out N.root w = M.out M.root w)
    (basic : Runs D w a false) (extended : Runs D w a true) :
    (∀ i ∈ L.names, target D N a i (q (D.start i)) = q (L.entry (L.β i))) ∧
    Sources D N q a false := by
  obtain ⟨short, sources⟩ := basic.decode A z same
  have extra := (extended.decode A z same).1
  have plain : Observed L.names L.p L.β (trial D N q a) := by
    simpa [Layers.action, Layers.extra] using short
  have all := observed_rigidity L.distinct L.sys L.balanced L.separated plain extra
  exact ⟨fun i hi => ((trial_eq z a).mp (all i hi)).2, sources all⟩

end OpenWalk.Sparse
