import HubRuns

namespace OpenWalk.Sparse

variable {ι U V : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {L : Layers M ι Empty} {D : Layout L} {d p j : Nat} {i : ι}
  {w : List Bool} {states : List U} {W : Nat}

/-- Injectivity is needed only on the list of names. -/
theorem map_injective {f : ι → ι} {xs : List ι} (h : (xs.map f).Nodup) :
    ∀ i ∈ xs, ∀ k ∈ xs, f i = f k → i = k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro i hi k hk eq
    rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hk with rfl | hk'
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨k, hk', eq.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨i, hi', eq⟩)).elim
    · exact ih h.2 i hi' k hk' eq

def Main (D : Layout L) (d : Nat) (u : U) : Prop :=
  ∃ i ∈ L.names, ∃ j < d, u = path M.zero (D.start i) j

namespace Scheme

variable (A : Scheme D d p)
include A

theorem unique_end (inj : Function.Injective M.zero) :
    ∀ a ∈ L.names, ∀ b ∈ L.names, D.start (L.β a) = D.start (L.β b) → a = b := by
  intro a ha b hb eq
  have ba := L.beta_mem ha
  have bb := L.beta_mem hb
  apply map_injective (L.sys.beta.symm.nodup L.distinct) _ ha _ hb
  apply L.entry_inj _ ba _ bb
  apply cancel_path inj p
  dsimp only
  rw [← A.size _ ba, D.endCode _ ba, A.size _ ba, ← A.size _ bb, D.endCode _ bb, eq]

theorem hub_targets (z : ZeroIso M N q) (same : N.out N.root w = M.out M.root w)
    (runs : ∀ a : Layer d p, Runs D w a false ∧ Runs D w a true) :
    ∀ b : Fin 2, ∀ i ∈ L.names,
      N.step (q (path M.zero (D.start (L.α i)) (p + b.val))) true = q (L.entry (L.β i)) := by
  intro b i hi
  obtain ⟨basic, extended⟩ := runs (.hub b)
  have hit := (recover_layer A z same basic extended).1 i hi
  rw [target, front, Machine.after_zeros, z.path, path_add, A.next_start hi] at hit
  exact hit

/-- Rigidity fixes the final target.  The observation from a named
    source supplies the intervening zero response. -/
theorem ordinary_target (z : ZeroIso M N q) (inj : Function.Injective M.zero)
    (same : N.out N.root w = M.out M.root w)
    (runs : ∀ a : Layer d p, Runs D w a false ∧ Runs D w a true)
    (hi : i ∈ L.names) (hj : Ordinary d p j) :
    N.step (q (path M.zero (D.start i) j)) true =
      q (path M.zero (D.start i) (j + (A.bit j i).val)) := by
  obtain ⟨basic, extended⟩ := runs (.ordinary j hj)
  obtain ⟨forced, sources⟩ := recover_layer A z same basic extended
  have raw := sources i hi
  rw [segment, front] at raw
  have mid := (split_out (split_out raw).1).2
  rw [Machine.out, Machine.out, Machine.after_zeros, Machine.after_zeros, z.path,
      A.localStep j hj i hi] at mid
  have named := forced i hi
  rw [target, front, Machine.after_append, Machine.after, Machine.after_zeros,
      Machine.after_zeros, z.path] at named
  apply blind_recovery z inj A.marks L.sys.alpha (A.unique_end inj)
    hi A.room (A.width i hi) (A.bit j i) (A.fits j hj i hi) (A.next_start hi)
  · intro a ha
    have ba := L.beta_mem ha
    rw [A.hub_targets z same runs _ a ha, z.path, ← A.size _ ba, D.endCode _ ba]
  · exact (List.cons.inj mid).2
  · have bi := L.beta_mem hi
    rw [named, z.path, ← A.size _ bi, D.endCode _ bi]

theorem main_targets (counter : Counter M states W) (z : ZeroIso M N q)
    (same : N.out N.root w = M.out M.root w)
    (runs : ∀ a : Layer d p, Runs D w a false ∧ Runs D w a true) :
    ∀ u, Main D d u → N.step (q u) true = q (M.step u true) := by
  rintro _ ⟨i, hi, j, hj, rfl⟩
  by_cases hub : j = p ∨ j = p+1
  · obtain ⟨b, hb⟩ : ∃ b : Fin 2, j = p + b.val := by
      rcases hub with eq | eq
      · exact ⟨0, eq⟩
      · exact ⟨1, eq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (L.sys.alpha.symm.subset hi)
    rw [hb, A.jump b a ha, A.hub_targets z same runs b a ha]
  · have valid : Ordinary d p j := ⟨hj, fun h => hub (.inl h), fun h => hub (.inr h)⟩
    rw [A.localStep j valid i hi]
    exact A.ordinary_target z (counter_injective counter) same runs hi valid

/-- Conditional checking theorem.  The only data concerning the challenger
    are its state budget, an exhaustive pool and equality of one response.
    The guard and coverage for replay are properties of the reference. -/
theorem identify {pool : List V} (counter : Counter M states W)
    (allN : ∀ y, y ∈ pool) (cap : pool.length ≤ states.length)
    (initial : ∃ v, w = zeros (states.length + W) ++ v)
    (runs : ∀ a : Layer d p, Runs D w a false ∧ Runs D w a true)
    (guarded : Guarded M (Main D d) W M.root w)
    (cover : ∀ u, UsesOne M u M.root w)
    (same : N.out N.root w = M.out M.root w) :
    ∃ q, RootedIso M N q :=
  OpenWalk.identify counter allN cap initial guarded cover same
    (fun _ z => A.main_targets counter z same runs)

end Scheme
end OpenWalk.Sparse
