import OpenWalk

/- Rooted binary Mealy machines, with no observation of a terminal state. -/
namespace OpenWalk

structure Machine (σ : Type) where
  root : σ
  step : σ → Bool → σ
  emit : σ → Bool → Bool

variable {ι σ : Type} {M : Machine ι} {N : Machine σ} {q : ι → σ}
  {names : List ι} {pool : List σ} {W : Nat} {main : ι → Prop}

abbrev Machine.zero (M : Machine ι) (i : ι) := M.step i false
abbrev Machine.bit (M : Machine ι) (i : ι) := M.emit i false

def Machine.out (M : Machine ι) (i : ι) : List Bool → List Bool
  | [] => []
  | b :: w => M.emit i b :: M.out (M.step i b) w

structure ZeroIso (M : Machine ι) (N : Machine σ) (q : ι → σ) : Prop where
  inj : ∀ i j, q i = q j → i = j
  onto : ∀ y, ∃ i, q i = y
  root : N.root = q M.root
  emit : ∀ i, N.bit (q i) = M.bit i
  next : ∀ i, N.zero (q i) = q (M.zero i)

structure RootedIso (M : Machine ι) (N : Machine σ) (q : ι → σ) : Prop
    extends ZeroIso M N q where
  one : ∀ i, N.emit (q i) true = M.emit i true ∧ N.step (q i) true = q (M.step i true)

/-- The counter hypothesis concerns the reference only. -/
structure Counter (M : Machine ι) (names : List ι) (W : Nat) : Prop where
  all : ∀ i, i ∈ names
  distinct : names.Nodup
  covers : ∀ i, ∃ t < names.length, path M.zero M.root t = i
  lap : path M.zero M.root names.length = M.root
  positive : 0 < W
  windows : Windows names M.zero M.bit W

theorem zero_prefix {i : ι} {y : σ} {n : Nat} {w : List Bool}
    (e : N.out y (List.replicate n false ++ w) = M.out i (List.replicate n false ++ w)) :
    ∀ t < n, N.bit (path N.zero y t) = M.bit (path M.zero i t) := by
  induction n generalizing i y with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, Machine.out, List.cons.injEq] at e
    intro t ht
    cases t with
    | zero => exact e.1
    | succ t =>
      rw [Nat.add_comm, path_add, path_add]
      exact ih e.2 t (by omega)

/-- Exactly k+W zeros, followed by an arbitrary suffix. The challenger's
    root, zero column, return at time k and full state count are forced. -/
theorem zero_lock (counter : Counter M names W) (allN : ∀ y, y ∈ pool)
    (cap : pool.length ≤ names.length) {w : List Bool}
    (e : N.out N.root (List.replicate (names.length + W) false ++ w) =
         M.out M.root (List.replicate (names.length + W) false ++ w)) :
    ∃ q, ZeroIso M N q ∧ (names.map q).Perm pool ∧
      path N.zero N.root names.length = N.root := by
  let P : Plan ι Unit := ⟨fun _ => M.root, fun _ => names.length⟩
  let x (_ : Unit) := path N.zero N.root
  have cover : Covers P names M.zero := by
    refine ⟨fun _ => counter.all _, ?_⟩
    intro i _
    obtain ⟨t, ht, hit⟩ := counter.covers i
    exact ⟨(), t, ht, hit⟩
  have data : Record P M.zero M.bit pool (some ∘ N.zero) N.bit W x :=
    ⟨fun _ _ _ => allN _, fun _ => zero_prefix e, fun _ _ _ => rfl⟩
  obtain ⟨q, h⟩ := recover (fun _ => N.root) counter.distinct cap counter.positive
    (fun _ _ => counter.all _) cover counter.windows data
  refine ⟨q, ?_, h.visits, h.closed counter.positive () counter.lap⟩
  refine ⟨fun i j => h.injective i (counter.all _) j (counter.all _), ?_,
    h.aligned () 0 (Nat.add_pos_right _ counter.positive),
    fun i => h.label i (counter.all _), fun i => Option.some.inj (h.edge i (counter.all _))⟩
  intro y
  obtain ⟨i, _, eq⟩ := h.surjective y (allN _)
  exact ⟨i, eq⟩

theorem ZeroIso.path (z : ZeroIso M N q) (i : ι) (t : Nat) :
    OpenWalk.path N.zero (q i) t = q (OpenWalk.path M.zero i t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg N.zero ih).trans (z.next _)

/-- The W following outputs locate a single target. No output after
    this window is needed, even for the last such cell. -/
theorem ZeroIso.locate (z : ZeroIso M N q) (counter : Counter M names W)
    {i : ι} {y : σ} {w : List Bool}
    (e : N.out y (List.replicate W false ++ w) = M.out i (List.replicate W false ++ w)) :
    y = q i := by
  obtain ⟨j, rfl⟩ := z.onto y
  apply congrArg q
  apply counter.windows j (counter.all _) i (counter.all _)
  intro t ht
  have eq := zero_prefix e t ht
  rw [z.path, z.emit] at eq
  exact eq

/-- The guard and coverage are properties of the reference word alone.
    A 1 outside the main set must be followed by W zeros. -/
def Guarded (M : Machine ι) (main : ι → Prop) (W : Nat) (i : ι) : List Bool → Prop
  | [] => True
  | b :: w => (b = true → main i ∨ ∃ v, w = List.replicate W false ++ v) ∧
              Guarded M main W (M.step i b) w

def UsesOne (M : Machine ι) (j i : ι) : List Bool → Prop
  | [] => False
  | b :: w => (j = i ∧ b = true) ∨ UsesOne M j (M.step i b) w

/-- Once main targets are known, replay from the root handles all 1
    outputs, connectors, and remaining 1 targets in chronological order. -/
theorem ZeroIso.replay (z : ZeroIso M N q) (counter : Counter M names W)
    (known : ∀ i, main i → N.step (q i) true = q (M.step i true))
    {i : ι} {w : List Bool} (guarded : Guarded M main W i w)
    (e : N.out (q i) w = M.out i w) (j : ι) (used : UsesOne M j i w) :
    N.emit (q j) true = M.emit j true ∧ N.step (q j) true = q (M.step j true) := by
  induction w generalizing i with
  | nil => exact False.elim used
  | cons b w ih =>
    have eq := List.cons.inj e
    have step : N.step (q i) b = q (M.step i b) := by
      cases b with
      | false => exact z.next i
      | true =>
        rcases guarded.1 rfl with h | ⟨v, rfl⟩
        · exact known i h
        · exact z.locate counter eq.2
    rcases used with ⟨rfl, rfl⟩ | later
    · exact ⟨eq.1, step⟩
    · have tail := eq.2
      rw [step] at tail
      exact ih guarded.2 tail later

/-- Conditional full-table theorem. The supplied inference concerns
    only main 1-targets, with no assumptions on any 1-output. -/
theorem identify (counter : Counter M names W) (allN : ∀ y, y ∈ pool)
    (cap : pool.length ≤ names.length) {w : List Bool}
    (initial : ∃ v, w = List.replicate (names.length + W) false ++ v)
    (guarded : Guarded M main W M.root w) (cover : ∀ j, UsesOne M j M.root w)
    (e : N.out N.root w = M.out M.root w)
    (supply : ∀ q, ZeroIso M N q → ∀ i, main i → N.step (q i) true = q (M.step i true)) :
    ∃ q, RootedIso M N q := by
  obtain ⟨v, rfl⟩ := initial
  obtain ⟨q, z, _, _⟩ := zero_lock counter allN cap e
  rw [z.root] at e
  exact ⟨q, z, fun i => z.replay counter (supply q z) guarded e i (cover i)⟩

end OpenWalk
