import BlindHub

/- The literal 1110 and 0110 marker calculation, independent of Layout,
   its code parser, and any restrictions on the counter length. -/
namespace OpenWalk.Sparse

variable {U ι : Type} {M : Machine U} {x y : U} {names : List ι}
  {entry start : ι → U} {α : ι → ι}

/-- A stretch made of single zeros and arbitrary bits followed by zero. -/
inductive Quiet (M : Machine U) : U → U → Prop
  | nil (u) : Quiet M u u
  | zero {u v} : M.bit u = false → Quiet M (M.zero u) v → Quiet M u v
  | pair {u v} : M.bit (M.zero u) = false → Quiet M (M.zero (M.zero u)) v → Quiet M u v

def pairs : List Bool → List Bool
  | [] => []
  | b :: bs => b :: false :: pairs bs

theorem path_succ (M : Machine U) (u : U) (n : Nat) :
    path M.zero u (n+1) = path M.zero (M.zero u) n := by
  rw [Nat.add_comm, path_add]
  rfl

theorem quiet_data (data : List Bool)
    (h : M.out x (zeros (pairs data).length) = pairs data) :
    Quiet M x (path M.zero x (pairs data).length) := by
  induction data generalizing x with
  | nil => exact .nil _
  | cons b bs ih =>
    simp only [pairs, List.length_cons, zeros, List.replicate_succ, Machine.out,
      List.cons.injEq] at h
    rw [pairs, List.length_cons, List.length_cons, path_succ, path_succ]
    exact .pair h.2.1 (ih h.2.2)

theorem quiet_zeros (n : Nat) (h : M.out x (zeros n) = zeros n) :
    Quiet M x (path M.zero x n) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    simp only [zeros, List.replicate_succ, Machine.out, List.cons.injEq] at h
    rw [path_succ]
    exact .zero h.1 (ih h.2)

def DoubleOne (M : Machine U) (u : U) := M.bit u = true ∧ M.bit (M.zero u) = true

/-- A double one cannot begin in a quiet stretch, even on its final bit. -/
theorem Quiet.skip (h : Quiet M x y) (n : Nat) (hit : DoubleOne M (path M.zero x n)) :
    ∃ t ≤ n, path M.zero x n = path M.zero y t := by
  induction h generalizing n with
  | nil => exact ⟨n, Nat.le_refl _, rfl⟩
  | @zero u v bit _ ih =>
    cases n with
    | zero => exact Bool.noConfusion (bit.symm.trans hit.1)
    | succ n =>
      rw [path_succ] at hit ⊢
      obtain ⟨t, ht, eq⟩ := ih n hit
      exact ⟨t, by omega, eq⟩
  | @pair u v bit _ ih =>
    cases n with
    | zero => exact Bool.noConfusion (bit.symm.trans hit.2)
    | succ n =>
      rw [path_succ] at hit ⊢
      cases n with
      | zero => exact Bool.noConfusion (bit.symm.trans hit.1)
      | succ n =>
        rw [path_succ] at hit ⊢
        obtain ⟨t, ht, eq⟩ := ih n hit
        exact ⟨t, by omega, eq⟩

theorem Quiet.last (h : Quiet M x y) (prev : ∃ u, M.zero u = x ∧ M.bit u = false) :
    ∃ u, M.zero u = y ∧ M.bit u = false := by
  induction h with
  | nil => exact prev
  | zero bit _ ih => exact ih ⟨_, rfl, bit⟩
  | pair bit _ ih => exact ih ⟨_, rfl, bit⟩

/-- Every code begins 1110, every spacer begins 110.  The suffix of
    either stretch may be empty.  No marker exclusion is postulated. -/
structure Headers (M : Machine U) (names : List ι) (α : ι → ι)
    (entry start : ι → U) : Prop where
  seed : ∃ i, i ∈ names
  stays : ∀ i ∈ names, α i ∈ names
  code : ∀ i ∈ names, let u := entry i
    M.bit u = true ∧ M.bit (M.zero u) = true ∧ M.bit (M.zero (M.zero u)) = true ∧
    M.bit (M.zero (M.zero (M.zero u))) = false ∧
    Quiet M (M.zero (M.zero (M.zero (M.zero u)))) (start i)
  gap : ∀ i ∈ names, let u := start i
    M.bit u = true ∧ M.bit (M.zero u) = true ∧ M.bit (M.zero (M.zero u)) = false ∧
    Quiet M (M.zero (M.zero (M.zero u))) (entry (α i))

namespace Headers

/-- Read the literal layout, with an arbitrary number of data bits and
    any nonnegative amount of padding after each 110. -/
theorem of_words (seed : ∃ i, i ∈ names) (stays : ∀ i ∈ names, α i ∈ names)
    (code : ∀ i ∈ names, ∃ data, let n := (pairs data).length + 4
      M.out (entry i) (zeros n) = [true, true, true, false] ++ pairs data ∧
      path M.zero (entry i) n = start i)
    (gap : ∀ i ∈ names, ∃ t,
      M.out (start i) (zeros (t+3)) = [true, true, false] ++ zeros t ∧
      path M.zero (start i) (t+3) = entry (α i)) :
    Headers M names α entry start := by
  refine ⟨seed, stays, ?_, ?_⟩
  · intro i hi
    obtain ⟨data, obs, endAt⟩ := code i hi
    simp only [Nat.add_succ, Nat.add_zero, zeros, List.replicate_succ, Machine.out,
      List.cons_append, List.nil_append, List.cons.injEq] at obs
    rw [path_succ, path_succ, path_succ, path_succ] at endAt
    obtain ⟨b0, b1, b2, b3, rest⟩ := obs
    refine ⟨b0, b1, b2, b3, ?_⟩
    rw [← endAt]
    exact quiet_data data rest
  · intro i hi
    obtain ⟨t, obs, endAt⟩ := gap i hi
    simp only [Nat.add_succ, Nat.add_zero, zeros, List.replicate_succ, Machine.out,
      List.cons_append, List.nil_append, List.cons.injEq] at obs
    rw [path_succ, path_succ, path_succ] at endAt
    obtain ⟨b0, b1, b2, rest⟩ := obs
    refine ⟨b0, b1, b2, ?_⟩
    rw [← endAt]
    exact quiet_zeros t rest

variable (h : Headers M names α entry start)
include h

theorem classify {i : ι} (hi : i ∈ names) (n : Nat) (hit : DoubleOne M (path M.zero (entry i) n)) :
    ∃ k ∈ names, path M.zero (entry i) n = entry k ∨
      path M.zero (entry i) n = M.zero (entry k) ∨ path M.zero (entry i) n = start k := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => exact ⟨i, hi, .inl rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨i, hi, .inr (.inl rfl)⟩
      | succ n =>
        rw [path_succ, path_succ] at hit ⊢
        obtain ⟨_, _, _, bit, rest⟩ := h.code i hi
        obtain ⟨t, ht, eq⟩ := (Quiet.pair bit rest).skip n hit
        rw [eq] at hit ⊢
        cases t with
        | zero => exact ⟨i, hi, .inr (.inr rfl)⟩
        | succ t =>
          rw [path_succ] at hit ⊢
          obtain ⟨_, _, bit', rest'⟩ := h.gap i hi
          obtain ⟨s, hs, eq'⟩ := (Quiet.pair bit' rest').skip t hit
          rw [eq'] at hit ⊢
          exact ih s (by omega) (h.stays i hi) hit

theorem markers {states : List U} {W : Nat} (counter : Counter M states W) :
    Anchors M names start ∧
      (∀ u, M.out u (zeros 4) = [true, true, true, false] ↔ ∃ i ∈ names, u = entry i) := by
  have inj := counter_injective counter
  have every (u : U) (hit : DoubleOne M u) :
      ∃ k ∈ names, u = entry k ∨ u = M.zero (entry k) ∨ u = start k := by
    obtain ⟨i, hi⟩ := h.seed
    obtain ⟨t, ht, arrive⟩ := counter.covers (entry i)
    obtain ⟨s, _, arrive'⟩ := counter.covers u
    have eq : path M.zero (entry i) (states.length - t + s) = u := by
      rw [← arrive, path_add, ← path_add M.zero M.root,
        Nat.add_sub_of_le (Nat.le_of_lt ht), counter.lap, arrive']
    rw [← eq] at hit ⊢
    exact h.classify hi _ hit
  constructor
  · intro u
    change [M.bit u, M.bit (M.zero u), M.bit (M.zero (M.zero u)),
      M.bit (M.zero (M.zero (M.zero u)))] = _ ↔ _
    simp only [List.cons.injEq, and_true]
    constructor
    · rintro ⟨b0, b1, b2, b3⟩
      obtain ⟨k, hk, first | second | atStart⟩ := every (M.zero u) ⟨b1, b2⟩
      · rw [first] at b3
        exact Bool.noConfusion (b3.symm.trans (h.code k hk).2.2.1)
      · rw [inj second] at b0
        exact Bool.noConfusion (b0.symm.trans (h.code k hk).1)
      · exact ⟨k, hk, atStart⟩
    · rintro ⟨k, hk, eq⟩
      obtain ⟨_, _, _, bit, rest⟩ := h.code k hk
      obtain ⟨v, hv, bv⟩ := rest.last ⟨_, rfl, bit⟩
      obtain ⟨b1, b2, b3, _⟩ := h.gap k hk
      rw [eq]
      exact ⟨(congrArg M.bit (inj (eq.trans hv.symm))).trans bv, b1, b2, b3⟩
  · intro u
    change [M.bit u, M.bit (M.zero u), M.bit (M.zero (M.zero u)),
      M.bit (M.zero (M.zero (M.zero u)))] = _ ↔ _
    simp only [List.cons.injEq, and_true]
    constructor
    · rintro ⟨b0, b1, b2, _⟩
      obtain ⟨k, hk, first | second | atStart⟩ := every u ⟨b0, b1⟩
      · exact ⟨k, hk, first⟩
      · rw [second] at b2
        exact Bool.noConfusion (b2.symm.trans (h.code k hk).2.2.2.1)
      · rw [atStart] at b2
        exact Bool.noConfusion (b2.symm.trans (h.gap k hk).2.2.1)
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨b0, b1, b2, b3, _⟩ := h.code k hk
      exact ⟨b0, b1, b2, b3⟩

end Headers
end OpenWalk.Sparse
