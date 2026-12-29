import Std

/- A word is its natural-number value, most significant bit first.
   Leading zeroes are implicit. The widths are fixed in the formulas. -/
namespace Eight

def F (u : Nat) := [0,3,2,1,4,7][u]?.getD 0
def G (v : Nat) := [0,1,3,6,4,5][v]?.getD 0

def block (u v e : Nat) := 32 * F u + 16 + 8 * e + G v

def legal (u v e : Nat) : Bool :=
  (u == 0 || v == 0 || (u ≤ v + 1 && v ≤ u + 1)) &&
  (e == 0 || (u != 0 && (v == 2 || v == 4)))

/-- Eight bits at offset j of the two blocks with padding zeroes between them. -/
def window (left right padding j : Nat) :=
  (left * 2 ^ (8 + padding) + right) / 2 ^ (8 + padding - j) % 256

def weight (z : Nat) :=
  ((List.range 8).map fun i => z / 2 ^ i % 2).sum

/-- Entries (word, phase, label) with multiplicities. -/
def ordinary : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    let v := i + 1
    (List.range 6).flatMap fun u =>
    (List.range 6).flatMap fun w =>
    (List.range 2).flatMap fun a =>
    (List.range 2).flatMap fun b =>
    if legal u v a && legal v w b && a * b == 0 then
      (List.range 8).map fun j => (window (block u v a) (block v w b) 0 j, j, v)
    else []

/-- Both synchronization bits are forced to zero at a special boundary. -/
def special : List Nat :=
  (List.range 6).flatMap fun u =>
  (List.range 6).flatMap fun w =>
  (List.range 20).map fun j => window (block u 0 0) (block 0 w 0) 12 j

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem sizes : ordinary.length = 896 ∧ special.length = 720 := by decide +kernel

/-- Make a 256-byte table by OR-ing 8j + v into byte z for every (z,j,v).
    No consistency is assumed when constructing it. The two checks below
    verify its answers against every original entry and special window. -/
def packed : Nat :=
  ordinary.foldl (fun n e => n ||| ((e.2.1 * 8 + e.2.2) <<< (8 * e.1))) 0

def decode (word : Nat) : Nat × Nat :=
  let tag := (packed >>> (8 * word)) % 256
  (tag / 8, tag % 8)

theorem check_ordinary :
    (ordinary.all fun e => decode e.1 == e.2 && 2 ≤ weight e.1) = true := by decide +kernel

theorem check_special :
    (special.all fun z => decode z == (0, 0)) = true := by decide +kernel

theorem count_words : (ordinary.map Prod.fst).eraseDups.length = 118 := by decide +kernel

/-- Ordinary circumstances, in the notation of the local code.
    The last two conditions apply to the two synchronization bits. -/
structure Ordinary (u v w a b j : Nat) : Prop where
  hu : u < 6
  hv : 0 < v
  hv' : v < 6
  hw : w < 6
  ha : a < 2
  hb : b < 2
  hj : j < 8
  left : u = 0 ∨ (u ≤ v + 1 ∧ v ≤ u + 1)
  right : w = 0 ∨ (w ≤ v + 1 ∧ v ≤ w + 1)
  disjoint : a * b = 0
  first : a = 1 → u ≠ 0 ∧ (v = 2 ∨ v = 4)
  second : b = 1 → w = 2 ∨ w = 4

def word (u v w a b j : Nat) := window (block u v a) (block v w b) 0 j
def exceptional (u w j : Nat) := window (block u 0 0) (block 0 w 0) 12 j

variable {u v w a b j : Nat}

theorem ordinary_entry (h : Ordinary u v w a b j) :
    (word u v w a b j, j, v) ∈ ordinary := by
  obtain ⟨hu,hv,hv',hw,ha,hb,hj,hl,hr,hd,hf,hs⟩ := h
  have ok : (legal u v a && legal v w b && a * b == 0) = true := by
    simp [legal, hd]
    omega
  simp only [ordinary, List.mem_flatMap, List.mem_range]
  refine ⟨v - 1, by omega, u, hu, w, hw, a, ha, b, hb, ?_⟩
  rw [Nat.sub_add_cancel hv, ite_eq_left ok]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem read_ordinary (h : Ordinary u v w a b j) :
    decode (word u v w a b j) = (j, v) ∧ 2 ≤ weight (word u v w a b j) := by
  have e := List.all_eq_true.mp check_ordinary _ (ordinary_entry h)
  simpa using e

theorem read_special (hu : u < 6) (hw : w < 6) (hj : j < 20) :
    decode (exceptional u w j) = (0, 0) := by
  have mem : exceptional u w j ∈ special := by
    simp only [special, List.mem_flatMap, List.mem_range]
    exact ⟨u, hu, w, hw, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  exact eq_of_beq (List.all_eq_true.mp check_special _ mem)

theorem unique_pair {u' v' w' a' b' j' : Nat}
    (h : Ordinary u v w a b j) (h' : Ordinary u' v' w' a' b' j')
    (eq : word u v w a b j = word u' v' w' a' b' j') :
    j = j' ∧ v = v' := by
  exact Prod.mk.inj ((read_ordinary h).1.symm.trans
    ((congrArg decode eq).trans (read_ordinary h').1))

theorem separated {u' w' j' : Nat} (h : Ordinary u v w a b j)
    (hu : u' < 6) (hw : w' < 6) (hj : j' < 20) :
    word u v w a b j ≠ exceptional u' w' j' := by
  intro eq
  have same := (read_ordinary h).1.symm.trans
    ((congrArg decode eq).trans (read_special hu hw hj))
  exact (Nat.ne_of_gt h.hv) (Prod.mk.inj same).2

theorem minimum_attained :
    Ordinary 0 1 0 0 0 0 ∧ weight (word 0 1 0 0 0 0) = 2 := by
  constructor
  · constructor <;> decide
  · decide

end Eight
