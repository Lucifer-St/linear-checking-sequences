import CodeRead

/- The two machines may have different state types.  Outputs are sampled
   before the transition.  The start of a block is one zero step AFTER
   the start of its 0110 marker. -/
namespace OpenWalk.Sparse

variable {U V ι : Type} {M : Machine U} {N : Machine V} {q : U → V}
  {names : List ι} {start : ι → U} {α β : ι → ι} {i : ι}
  {x : U} {y : V} {d p j δ n m : Nat}

/-- The 0110 marker may wrap around the end of the counter. -/
def Anchors (M : Machine U) (names : List ι) (start : ι → U) : Prop :=
  ∀ u, M.out u (zeros 4) = [false, true, true, false] ↔
    ∃ k ∈ names, M.zero u = start k

theorem cancel_path {f : U → U} (inj : Function.Injective f) (n : Nat) :
    Function.Injective (fun u => path f u n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (inj h)

/-- A covered return lap suffices for cancellation. -/
theorem counter_injective {states : List U} {W : Nat} (c : Counter M states W) :
    Function.Injective M.zero := by
  have lap (u : U) : path M.zero u states.length = u := by
    obtain ⟨t, _, rfl⟩ := c.covers u
    rw [← path_add, Nat.add_comm, path_add, c.lap]
  intro u v h
  obtain ⟨_, ht, _⟩ := c.covers u
  have step (a : U) : path M.zero (M.zero a) (states.length - 1) = a := by
    change path M.zero (path M.zero a 1) _ = a
    rw [← path_add, show 1 + (states.length - 1) = states.length by omega, lap]
  exact (step u).symm.trans ((congrArg (fun a => path M.zero a (states.length - 1)) h).trans
    (step v))

theorem window_slice {u v : U} {a b ℓ : Nat} (fit : a + b ≤ ℓ)
    (same : M.out u (zeros ℓ) = M.out v (zeros ℓ)) :
    M.out (path M.zero u a) (zeros b) = M.out (path M.zero v a) (zeros b) := by
  have split : zeros ℓ = zeros a ++ (zeros b ++ zeros (ℓ - (a + b))) := by
    simp only [zeros, List.replicate_append_replicate]
    rw [show a + (b + (ℓ - (a + b))) = ℓ by omega]
  rw [split] at same
  have piece := (split_out (split_out same).2).1
  rw [Machine.after_zeros, Machine.after_zeros] at piece
  exact piece

/-- Only four bits of the intervening zero response are used.  The
    marker starts at position n-1, possibly the very first bit.
    Its name remains unknown. -/
theorem locate_offset (z : ZeroIso M N q) (marks : Anchors M names start)
    (hi : i ∈ names) (left : 0 < n) (right : 3 ≤ m)
    (ref : path M.zero x n = start i)
    (same : N.out y (zeros (n + m)) = M.out x (zeros (n + m))) :
    ∃ k ∈ names, path N.zero y (n + m) = q (path M.zero (start k) m) := by
  obtain ⟨u, rfl⟩ := z.onto y
  rw [z.zeros_out] at same
  have pred (a : U) : M.zero (path M.zero a (n-1)) = path M.zero a n := by
    change path M.zero a (n-1+1) = _
    rw [Nat.sub_add_cancel left]
  have piece := window_slice (a := n-1) (b := 4) (by omega) same
  have hit := (marks _).mpr ⟨i, hi, (pred x).trans ref⟩
  obtain ⟨k, hk, eq⟩ := (marks _).mp (piece.trans hit)
  rw [pred] at eq
  refine ⟨k, hk, ?_⟩
  rw [z.path, path_add, eq]

/-- j=d-1 requires the self-loop, whereas j=d-2 allows either bit. -/
theorem last_two (hd : 2 ≤ d) (b : Fin 2) :
    (d-1 + b.val < d ↔ b.val = 0) ∧ d-2 + b.val < d := by
  omega

/-- Minimal local inference.  The competitor's first 1-target y is
    arbitrary.  Its next zero run has the prescribed length δ-j+p.
    The endpoint after the second 1 and p zeros is already named.
    No hypothesis constrains y to a block, a code or a short edge. -/
theorem blind_recovery (z : ZeroIso M N q) (inj : Function.Injective M.zero)
    (marks : Anchors M names start) (perm : (names.map α).Perm names)
    (unique : ∀ a ∈ names, ∀ b ∈ names, start (β a) = start (β b) → a = b)
    (hi : i ∈ names) (hp : 3 ≤ p) (space : d ≤ δ)
    (b : Fin 2) (fit : j + b.val < d)
    (step : path M.zero (start i) δ = start (α i))
    (hub : ∀ a ∈ names,
      path N.zero (N.step (q (path M.zero (start (α a)) (p + b.val))) true) p =
        q (start (β a)))
    (same : N.out y (zeros (δ-j+p)) =
      M.out (path M.zero (start i) (j+b.val)) (zeros (δ-j+p)))
    (named : path N.zero (N.step (path N.zero y (δ-j+p)) true) p = q (start (β i))) :
    y = q (path M.zero (start i) (j+b.val)) := by
  let n := δ - (j + b.val)
  have hn : 0 < n := by unfold n; omega
  have add : j + b.val + n = δ := by unfold n; omega
  have size : δ-j+p = n + (p + b.val) := by omega
  have reach : path M.zero (path M.zero (start i) (j+b.val)) n = start (α i) := by
    rw [← path_add, add, step]
  rw [size] at same named
  have ai := perm.subset (List.mem_map_of_mem hi)
  obtain ⟨k, hk, hit⟩ := locate_offset z marks ai hn (by omega) reach same
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (perm.symm.subset hk)
  rw [hit, hub a ha] at named
  have eq := unique a ha i hi (z.inj _ _ named)
  subst a
  obtain ⟨u, rfl⟩ := z.onto y
  rw [z.path] at hit
  apply congrArg q
  apply cancel_path inj (n + (p + b.val))
  dsimp only
  rw [z.inj _ _ hit, path_add M.zero (path M.zero _ _) n, reach]

end OpenWalk.Sparse
