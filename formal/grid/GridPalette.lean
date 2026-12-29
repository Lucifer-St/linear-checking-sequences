import GridMatrices

namespace AffineGrid
open AffineEnergy

variable {m : Nat}

/-- Exact quotient ranges of the four carries before any swaps. -/
theorem base_ranges (odd : m % 2 = 1) (x : Point m) :
    let c := baseColor odd x
    0 ≤ c.u / m ∧ c.u / m < 2 ∧ -4 ≤ c.v / m ∧ c.v / m < 1 ∧
    0 ≤ c.s / m ∧ c.s / m < 2 ∧ -1 ≤ c.t / m ∧ c.t / m < 4 := by
  have hm : 0 < (m : Int) := by omega
  obtain ⟨hu, hv, hd, ht⟩ := divisible odd x
  have eu := Int.ediv_mul_cancel hu
  have ev := Int.ediv_mul_cancel hv
  have ed := Int.ediv_mul_cancel hd
  have et := Int.ediv_mul_cancel ht
  dsimp only
  have lower {z q : Int} (eq : z / m * m = z) (lo : (q-1)*m < z) : q ≤ z / m := by
    apply Classical.byContradiction
    intro h
    have hu : z / m ≤ q-1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hm)
    omega
  refine ⟨lower eu ?_, (Int.ediv_lt_iff_lt_mul hm).mpr ?_,
    lower ev ?_, (Int.ediv_lt_iff_lt_mul hm).mpr ?_,
    lower ed ?_, (Int.ediv_lt_iff_lt_mul hm).mpr ?_,
    lower et ?_, (Int.ediv_lt_iff_lt_mul hm).mpr ?_⟩
  all_goals
    simp only [baseColor, paint, a, b]
    omega

/-- Rank the Manhattan ball of radius four. The transformed coordinates
    s = i+j+4 and d = i-j+4 lie in [0,8] and have the same parity.
    Thus 9s+d is even and its half ranges from 0 to 40. -/
def rank (i j : Int) := 5*i + 4*j + 20
def dx (z : Int) := ((2*z)/9 + (2*z)%9) / 2 - 4
def dy (z : Int) := ((2*z)/9 - (2*z)%9) / 2

theorem diamond {i j : Int} (h : i.natAbs + j.natAbs ≤ 4) :
    0 ≤ rank i j ∧ rank i j < 41 ∧ dx (rank i j) = i ∧ dy (rank i j) = j := by
  have left : (2*rank i j)/9 = i+j+4 := by unfold rank; omega
  have right : (2*rank i j)%9 = i-j+4 := by unfold rank; omega
  simp only [dx, dy, left, right]
  unfold rank
  omega

/-- Mixed-radix packing, from least to most significant: U, V, D, T,
    then the rank of the displacement. -/
def pack (u v d t z : Int) := u + 2*((v+4) + 5*(d + 2*((t+1) + 5*z)))

def unpack (m : Nat) (w : Int) : Color :=
  let z := w / 100
  ⟨w%2 * m + 2 * dx z, ((w/2)%5 - 4)*m + dy z - dx z,
   ((w/10)%2)*m, ((w/20)%5 - 1)*m⟩

theorem packing {u v d t z : Int}
    (hu : 0 ≤ u) (hu' : u < 2) (hv : -4 ≤ v) (hv' : v < 1)
    (hd : 0 ≤ d) (hd' : d < 2) (ht : -1 ≤ t) (ht' : t < 4)
    (hz : 0 ≤ z) (hz' : z < 41) :
    let w := pack u v d t z
    0 ≤ w ∧ w < 4100 ∧ w%2 = u ∧ (w/2)%5 - 4 = v ∧ (w/10)%2 = d ∧
    (w/20)%5 - 1 = t ∧ w/100 = z := by
  simp only [pack]
  omega

/-- For fixed m the decoding table has 4100 entries and is independent
    of the splicing choices. Its entries need not be distinct. -/
def palette (m : Nat) (code : Fin 4100) := unpack m code.val

theorem palette_covers (odd : m % 2 = 1) (R : Point m → Point m)
    (nearby : ∀ x, Nearby (R x) ((baseR odd).go x) 4) (x : Point m) :
    ∃ code : Fin 4100, palette m code = paint R (baseF odd).go x := by
  let c := baseColor odd x
  let i := a (R x) - a ((baseR odd).go x)
  let j := b (R x) - b ((baseR odd).go x)
  let w := pack (c.u/m) (c.v/m) (c.s/m) (c.t/m) (rank i j)
  obtain ⟨hu, hu', hv, hv', hd, hd', ht, ht'⟩ := base_ranges odd x
  obtain ⟨hz, hz', hi, hj⟩ := diamond (i := i) (j := j) (nearby x)
  obtain ⟨lo, high, eu, ev, ed, et, ez⟩ := packing hu hu' hv hv' hd hd' ht ht' hz hz'
  change 0 ≤ w at lo
  change w < 4100 at high
  refine ⟨⟨w.toNat, by omega⟩, ?_⟩
  change unpack m (w.toNat : Int) = _
  rw [Int.toNat_of_nonneg lo]
  obtain ⟨du, dv, dd, dt⟩ := divisible odd x
  simp only [unpack, w, c, eu, ev, ed, et, ez, hi, hj, Int.ediv_mul_cancel du,
    Int.ediv_mul_cancel dv, Int.ediv_mul_cancel dd, Int.ediv_mul_cancel dt]
  simp [baseColor, paint, i, j]
  omega

end AffineGrid
