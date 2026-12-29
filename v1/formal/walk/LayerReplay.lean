import WalkRigidity
import ZeroReplay

/- Relate the abstract tests to physical cells. Decoding a matching bit
   transcript into the stated endpoint observations is a hypothesis here. -/
namespace OpenWalk
open AffineEnergy AffineEnergy.Named

variable {ι J U V : Type} {M : Machine U} {N : Machine V} {q : U → V}

/-- Names index blocks, J indexes layers. The entry of a block denotes
    the physical start of its code, not the block's first state. -/
structure Layers (M : Machine U) (ι J : Type) where
  names : List ι
  α : ι → ι
  β : ι → ι
  p : ι → Black
  cell : J → ι → U
  entry : ι → U
  distinct : names.Nodup
  sys : System names α β p
  balanced : ZeroRows names α p
  separated : Separated names p
  entry_inj : ∀ i ∈ names, ∀ k ∈ names, entry i = entry k → i = k
  intended : ∀ j i, i ∈ names → M.step (cell j i) true = entry (β i)

def Layers.main (L : Layers M ι J) (u : U) : Prop :=
  ∃ j i, i ∈ L.names ∧ L.cell j i = u

/-- What a correct physical decoder has to extract for a layer.
    For a short step take E = id, and for a long one take E = α.
    The first endpoint needs a color and a block, but no predecessor.
    Each following endpoint uses an actual challenger 1-target. -/
def Decoded (L : Layers M ι J) (N : Machine V) (q : U → V) (j : J) (E : ι → ι) : Prop :=
  ∃ (C : Type) (P : Plan ι C) (r : Nat) (x : C → Nat → ι),
    0 < r ∧ Covers P L.names (E ∘ L.β) ∧ Windows L.names (E ∘ L.β) (ink L.p) r ∧
    (∀ c t, t < P.span c + r → x c t ∈ L.names) ∧
    (∀ c t, t < P.span c + r → ink L.p (x c t) = ink L.p (P.pos (E ∘ L.β) c t)) ∧
    (∀ c t, t+1 < P.span c + r → ∃ k ∈ L.names,
      N.step (q (L.cell j (x c t))) true = q (L.entry k) ∧ E k = x c (t+1))

variable {L : Layers M ι J} {j : J} {E : ι → ι}

/-- Record a failed landing explicitly if a target misses all code starts. -/
noncomputable def Layers.attempt (L : Layers M ι J) (N : Machine V) (q : U → V)
    (j : J) (i : ι) : Option ι := by
  classical
  exact if h : ∃ k ∈ L.names, N.step (q (L.cell j i)) true = q (L.entry k)
        then some h.choose else none

theorem Layers.attempt_eq (z : ZeroIso M N q) (L : Layers M ι J) (j : J) (i k : ι) :
    L.attempt N q j i = some k ↔
      k ∈ L.names ∧ N.step (q (L.cell j i)) true = q (L.entry k) := by
  unfold attempt
  split
  next h =>
    have spec := h.choose_spec
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact spec
    · intro hit
      exact congrArg some (L.entry_inj _ spec.1 _ hit.1
        (z.inj _ _ (spec.2.symm.trans hit.2)))
  next h =>
    exact ⟨fun e => (nomatch e), fun hit => (h ⟨k, hit⟩).elim⟩

theorem Decoded.observed (d : Decoded L N q j E) (z : ZeroIso M N q) :
    Observed L.names L.p (E ∘ L.β) (fun i => (L.attempt N q j i).map E) := by
  obtain ⟨C, P, r, x, positive, cover, sep, inside, response, next⟩ := d
  refine ⟨C, P, r, x, positive, cover, sep, inside, response, ?_⟩
  intro c t ht
  obtain ⟨k, hk, hit, e⟩ := next c t ht
  rw [(L.attempt_eq z j _ k).mpr ⟨hk, hit⟩, Option.map_some, e]

theorem Layers.recover_main (L : Layers M ι J) (z : ZeroIso M N q)
    (decoded : ∀ j, Decoded L N q j id ∧ Decoded L N q j L.α) :
    ∀ u, L.main u → N.step (q u) true = q (M.step u true) := by
  rintro _ ⟨j, i, hi, rfl⟩
  have short : Observed L.names L.p L.β (L.attempt N q j) := by
    simpa using (decoded j).1.observed z
  have all := observed_rigidity L.distinct L.sys L.balanced L.separated
    short ((decoded j).2.observed z)
  rw [L.intended j i hi]
  exact ((L.attempt_eq z j i _).mp (all i hi)).2

/-- A conditional theorem on the entire binary table. The hypotheses
    spell out the counter, guard, source coverage and local decoder.
    No properties of any unobserved challenger steps are postulated. -/
theorem Layers.identify (L : Layers M ι J) {states : List U} {pool : List V} {W : Nat}
    (counter : Counter M states W) (allN : ∀ y, y ∈ pool)
    (cap : pool.length ≤ states.length) {w : List Bool}
    (initial : ∃ v, w = List.replicate (states.length + W) false ++ v)
    (guarded : Guarded M L.main W M.root w) (cover : ∀ u, UsesOne M u M.root w)
    (e : N.out N.root w = M.out M.root w)
    (decode : ∀ q, ZeroIso M N q → ∀ j, Decoded L N q j id ∧ Decoded L N q j L.α) :
    ∃ q, RootedIso M N q :=
  OpenWalk.identify counter allN cap initial guarded cover e
    (fun q z => L.recover_main z (decode q z))

end OpenWalk
