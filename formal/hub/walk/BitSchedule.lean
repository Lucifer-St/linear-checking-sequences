import CodeRead

/- Reference schedules are occurrences of literal bit strings within
   the one input word. No challenger endpoint data are supplied. -/
namespace OpenWalk

variable {ι J C U V : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {L : Layers M ι J} {D : Layout L} {P : Plan ι C} {f : ι → ι} {names : List ι}
  {j : J} {long : Bool} {w : List Bool}

/-- Shift a source plan to a plan of endpoints in the same cycles. -/
def Plan.shift (P : Plan ι C) (f : ι → ι) : Plan ι C :=
  ⟨fun c => f (P.first c), P.span⟩

theorem Plan.shift_pos (P : Plan ι C) (f : ι → ι) (c : C) (t : Nat) :
    (P.shift f).pos f c t = f (P.pos f c t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg f ih

theorem Covers.shift (h : Covers P names f) (perm : (names.map f).Perm names) :
    Covers (P.shift f) names f := by
  constructor
  · intro c
    exact perm.subset (List.mem_map_of_mem (h.start c))
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (perm.symm.subset hi)
    obtain ⟨c, t, ht, hit⟩ := h.hits k hk
    exact ⟨c, t, ht, (P.shift_pos f c t).trans (congrArg f hit)⟩

abbrev Layers.action (L : Layers M ι J) (long : Bool) := L.extra long ∘ L.β

theorem Layers.action_perm (L : Layers M ι J) (long : Bool) :
    (L.names.map (L.action long)).Perm L.names := by
  cases long with
  | false => exact L.sys.beta
  | true =>
    change (L.names.map (L.α ∘ L.β)).Perm L.names
    rw [← List.map_map]
    exact (L.sys.beta.map L.α).trans L.sys.alpha

private theorem path_mem (L : Layers M ι J) (long : Bool) {i : ι} (hi : i ∈ L.names) (t) :
    path (L.action long) i t ∈ L.names := by
  induction t with
  | zero => exact hi
  | succ t ih => exact L.extra_mem long (L.beta_mem ih)

/-- Include the preceding input in each prefix, so both machines run
    from their actual roots. Only the specification fixes the lengths. -/
def Layout.run (D : Layout L) (j : J) (long : Bool) (lead : List Bool) (rep : ι) :
    Nat → List Bool
  | 0 => lead
  | t+1 => D.run j long lead rep t ++ D.segment j long (path (L.action long) rep t)

private theorem run_prefix (D : Layout L) (j : J) (long : Bool) (lead : List Bool) (rep : ι)
    {t n : Nat} (le : t ≤ n) :
    List.IsPrefix (D.run j long lead rep t) (D.run j long lead rep n) := by
  induction n with
  | zero =>
    have eq : t = 0 := by omega
    rw [eq]
    exact List.prefix_refl _
  | succ n ih =>
    by_cases eq : t = n + 1
    · rw [eq]
      exact List.prefix_refl _
    · exact List.prefix_append_of_prefix (ih (by omega))

theorem Layout.run_pos (D : Layout L) (j : J) (long : Bool) {lead : List Bool} {rep : ι}
    (hr : rep ∈ L.names) (start : M.after M.root lead = D.start rep) (t : Nat) :
    M.after M.root (D.run j long lead rep t) = D.start (path (L.action long) rep t) := by
  induction t with
  | zero => exact start
  | succ t ih =>
    rw [run, Machine.after_append, ih, D.advance j long (path_mem L long hr t)]
    rfl

/-- Each P.first is a reference source representative. The run starts
    there in M and has the required number of segments in the actual word.
    Other bits, including connectors, can be arbitrary here. -/
def Runs (D : Layout L) (w : List Bool) (j : J) (long : Bool) : Prop :=
  ∃ (C : Type) (P : Plan ι C) (r : Nat) (lead : C → List Bool),
    0 < r ∧ Covers P L.names (L.action long) ∧
    Windows L.names (L.action long) (ink L.p) r ∧
    (∀ c, M.after M.root (lead c) = D.start (P.first c)) ∧
    (∀ c, List.IsPrefix (D.run j long (lead c) (P.first c) (P.span c+r)) w)

/-- A single equality of binary responses implies the entire family of
    local endpoint observations. No assumption matches a challenger
    start to the designated representative, even on the first segment. -/
theorem Runs.decoded (h : Runs D w j long) (z : ZeroIso M N q)
    (e : N.out N.root w = M.out M.root w) :
    Decoded L N q j (L.extra long) := by
  classical
  obtain ⟨C, P, r, lead, positive, cover, sep, start, included⟩ := h
  let f := L.action long
  let y c t := N.after N.root (D.run j long (lead c) (P.first c) t)
  have readAt (c) (t) (ht : t < P.span c + r) :
      ∃ k ∈ L.names,
        N.step (N.after (y c t) (zeros (D.offset j))) true = q (L.entry k) ∧
        y c (t+1) = q (D.start (L.extra long k)) ∧
        ink L.p (L.extra long k) = ink L.p (f (P.pos f c t)) := by
    have sub := (run_prefix D j long (lead c) (P.first c) ht).trans (included c)
    obtain ⟨tail, eq⟩ := sub
    have same := e
    rw [← eq] at same
    have initial := (split_out same).1
    rw [Layout.run] at initial
    unfold y
    rw [Layout.run, Machine.after_append]
    have piece := (split_out initial).2
    rw [D.run_pos j long (cover.start c) (start c)] at piece
    exact D.read_segment z j long (path_mem L long (cover.start c) t) piece
  let k c t := if ht : t < P.span c + r then (readAt c t ht).choose else P.first c
  have spec (c) (t) (ht : t < P.span c + r) :
      k c t ∈ L.names ∧
      N.step (N.after (y c t) (zeros (D.offset j))) true = q (L.entry (k c t)) ∧
      y c (t+1) = q (D.start (L.extra long (k c t))) ∧
      ink L.p (L.extra long (k c t)) = ink L.p (f (P.pos f c t)) := by
    simpa only [k, dite_eq_left ht] using (readAt c t ht).choose_spec
  let x c t := L.extra long (k c t)
  refine ⟨C, P.shift f, r, x, positive, cover.shift (L.action_perm long), sep,
    fun c t ht => L.extra_mem long (spec c t ht).1, ?_, ?_⟩
  · intro c t ht
    rw [Plan.shift_pos]
    exact (spec c t ht).2.2.2
  · intro c t ht
    change t+1 < P.span c+r at ht
    have now := spec c t (by omega)
    have later := spec c (t+1) ht
    refine ⟨k c (t+1), later.1, ?_, rfl⟩
    have target := later.2.1
    rw [now.2.2.1, Machine.after_zeros, z.path,
      D.source j _ (L.extra_mem long now.1)] at target
    exact target

private theorem used_at {a : List Bool} {i u : U} (b : List Bool) (h : M.after i a = u) :
    UsesOne M u i (a ++ true :: b) := by
  induction a generalizing i with
  | nil => exact Or.inl ⟨h.symm, rfl⟩
  | cons _ _ ih => exact Or.inr (ih h)

/-- The source plan already certifies every main 1-visit in its layer. -/
theorem Runs.visits (h : Runs D w j long) {i : ι} (hi : i ∈ L.names) :
    UsesOne M (L.cell j i) M.root w := by
  obtain ⟨C, P, r, lead, _, cover, _, start, included⟩ := h
  obtain ⟨c, t, ht, rfl⟩ := cover.hits i hi
  have sub := (run_prefix D j long (lead c) (P.first c)
    (show t+1 ≤ P.span c+r by omega)).trans (included c)
  obtain ⟨tail, rfl⟩ := sub
  rw [Layout.run, Layout.segment, ← List.append_assoc, List.append_assoc _ (_ :: _),
    List.cons_append]
  apply used_at
  rw [Machine.after_append, D.run_pos j long (cover.start c) (start c), Machine.after_zeros,
    D.source j _ (path_mem L long (cover.start c) t)]
  rfl

/-- Full-table uniqueness from raw binary responses. The layout, schedule,
    guard and remaining source coverage concern only the specification.
    The challenger supplies just a state bound and one matching word. -/
theorem Layout.identify (D : Layout L) {states : List U} {pool : List V} {W : Nat}
    (counter : Counter M states W) (allN : ∀ y, y ∈ pool)
    (cap : pool.length ≤ states.length)
    (initial : ∃ v, w = zeros (states.length + W) ++ v)
    (runs : ∀ j, Runs D w j false ∧ Runs D w j true)
    (guarded : Guarded M L.main W M.root w)
    (rest : ∀ u, ¬ L.main u → UsesOne M u M.root w)
    (e : N.out N.root w = M.out M.root w) :
    ∃ q, RootedIso M N q := by
  apply L.identify counter allN cap initial guarded _ e
  · exact fun _ z j => ⟨(runs j).1.decoded z e, (runs j).2.decoded z e⟩
  · intro u
    by_cases h : L.main u
    · obtain ⟨j, _, hi, rfl⟩ := h
      exact (runs j).1.visits hi
    · exact rest u h

end OpenWalk
