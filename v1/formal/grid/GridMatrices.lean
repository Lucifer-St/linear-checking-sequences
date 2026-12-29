import GridStitch

/- No field structure is assumed. Doubling is invertible for odd m,
   and the other elementary operation is an integer translation mod m. -/
namespace AffineGrid

variable {m : Nat}

def double (x : Fin m) : Fin m :=
  if h : 2*x.val < m then ⟨2*x.val,h⟩ else ⟨2*x.val - m, by omega⟩

def half (odd : m % 2 = 1) (x : Fin m) : Fin m :=
  if x.val % 2 = 0 then ⟨x.val / 2, by omega⟩ else ⟨(x.val + m) / 2, by omega⟩

theorem double_half (odd : m % 2 = 1) (x : Fin m) : double (half odd x) = x := by
  apply Fin.ext
  unfold half
  split <;> unfold double <;> simp only <;> split <;> simp only <;> omega

theorem half_double (odd : m % 2 = 1) (x : Fin m) : half odd (double x) = x := by
  apply Fin.ext
  unfold half double
  split <;> split <;> simp only at * <;> omega

theorem double_carry (x : Fin m) :
    2*(x.val : Int) - (double x).val = 0 ∨ 2*(x.val : Int) - (double x).val = m := by
  unfold double
  split <;> simp only <;> omega

def shift (x : Fin m) (z : Int) : Fin m :=
  ⟨(((x.val : Int) + z) % m).toNat, by
    have hx := x.isLt
    have h := Int.emod_lt ((x.val : Int) + z) (b := m) (by omega)
    omega⟩

theorem shift_repr (x : Fin m) (z : Int) :
    ((shift x z).val : Int) = ((x.val : Int) + z) % m := by
  have hx := x.isLt
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem unshift (x : Fin m) (z : Int) : shift (shift x z) (-z) = x := by
  apply Fin.ext
  have h : ((shift (shift x z) (-z)).val : Int) = x.val := by
    rw [shift_repr, shift_repr, Int.emod_add_emod]
    rw [show (x.val : Int) + z + -z = x.val by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

theorem reshift (x : Fin m) (z : Int) : shift (shift x (-z)) z = x := by
  simpa using unshift x (-z)

theorem shift_carry (x : Fin m) (z : Int) :
    (m : Int) ∣ ((shift x z).val : Int) - x.val - z := by
  rw [shift_repr]
  refine ⟨-(((x.val : Int) + z) / m), ?_⟩
  rw [Int.mul_neg]
  have h := Int.emod_add_mul_ediv ((x.val : Int) + z) m
  omega

/-- R₀(a,b) = (a/2, 2b + 5(a/2)) in residues. -/
def baseR (odd : m % 2 = 1) : Permut (Point m) where
  go x := (half odd x.1, shift (double x.2) (5*((half odd x.1).val : Int)))
  back x := (double x.1, half odd (shift x.2 (-(5*(x.1.val : Int)))))
  left x := by simp only [double_half, unshift, half_double]
  right x := by simp only [half_double, double_half, reshift]

/-- F(a,b) = ((a + 5b)/2, 2b) in residues. -/
def baseF (odd : m % 2 = 1) : Permut (Point m) where
  go x := (half odd (shift x.1 (5*(x.2.val : Int))), double x.2)
  back x := (shift (double x.1) (-(5*((half odd x.2).val : Int))), half odd x.2)
  left x := by simp only [double_half, half_double, unshift]
  right x := by simp only [half_double, double_half, reshift]

def baseColor (odd : m % 2 = 1) := paint (baseR odd).go (baseF odd).go

private theorem half_carry (odd : m % 2 = 1) (x : Fin m) :
    2*((half odd x).val : Int) - x.val = 0 ∨ 2*((half odd x).val : Int) - x.val = m := by
  simpa only [double_half] using double_carry (half odd x)

private theorem carry_dvd {z : Int} (h : z = 0 ∨ z = m) : (m : Int) ∣ z := by
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

private theorem transfer_dvd {d x y : Int} (h : d ∣ x) (e : x = y) : d ∣ y := e ▸ h

theorem divisible (odd : m % 2 = 1) (x : Point m) :
    (m : Int) ∣ (baseColor odd x).u ∧ (m : Int) ∣ (baseColor odd x).v ∧
    (m : Int) ∣ (baseColor odd x).s ∧ (m : Int) ∣ (baseColor odd x).t := by
  have hu := carry_dvd (half_carry odd x.1)
  have hd := carry_dvd (double_carry x.2)
  have hv := shift_carry (double x.2) (5*((half odd x.1).val : Int))
  have ht := shift_carry x.1 (5*(x.2.val : Int))
  have hw := carry_dvd (half_carry odd (shift x.1 (5*(x.2.val : Int))))
  refine ⟨hu, ?_, hd, ?_⟩
  · have h := Int.dvd_add (Int.dvd_sub hv hd) (Int.dvd_add hu hu)
    simp only [baseColor, paint, baseR, baseF, a, b]
    exact transfer_dvd h (by omega)
  · have h := Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub
      (show (m : Int) ∣ 0 from ⟨0, by simp⟩) hd) hd) ht) hw
    simp only [baseColor, paint, baseR, baseF, a, b]
    exact transfer_dvd h (by omega)

end AffineGrid
