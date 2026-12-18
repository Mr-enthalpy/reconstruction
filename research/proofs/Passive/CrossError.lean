import Passive.Separation
import Passive.OrderError

/-! The limiting interference profile is a centered reciprocal difference. -/
namespace Passive.Aperture
noncomputable section
open Finset
variable {u h s : ℝ} {j : ℤ}

def profile (m : ℤ) := reciprocal (m-1)-reciprocal (m+1)
def pairWeight (m : ℤ) := weight (m-1)+weight (m+1)

theorem regular_profile (m : ℤ) (p : m-1 ≠ 0) (q : m+1 ≠ 0) :
    profile m = 2/((↑(m-1) : ℝ)*↑(m+1)) := by
  have hp : (↑(m-1):ℝ) ≠ 0 := by exact_mod_cast p
  have hq : (↑(m+1):ℝ) ≠ 0 := by exact_mod_cast q
  unfold profile reciprocal
  field_simp
  push_cast
  ring

theorem profile_kernel (m : ℤ) : profile m = Coherent.kernel m.natAbs := by
  by_cases p : m-1 = 0
  · norm_num [show m = 1 by omega,profile,reciprocal,Coherent.kernel]
  by_cases q : m+1 = 0
  · norm_num [show m = -1 by omega,profile,reciprocal,Coherent.kernel]
  by_cases z : m = 0
  · norm_num [z,profile,reciprocal,Coherent.kernel]
  rw [regular_profile m p q,Coherent.kernel,if_neg (by omega),if_neg (by omega)]
  congr 1
  have eq : (m.natAbs:ℝ) = |(m:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [eq,sq_abs]
  push_cast
  ring

theorem profile_bound (m : ℤ) : |profile m| ≤ pairWeight m := by
  by_cases p : m-1 = 0
  · norm_num [show m = 1 by omega,profile,reciprocal,pairWeight,weight]
  by_cases q : m+1 = 0
  · norm_num [show m = -1 by omega,profile,reciprocal,pairWeight,weight]
  rw [regular_profile m p q,pairWeight,weight,weight,if_neg p,if_neg q]
  have aux (x y : ℝ) : |2/(x*y)| ≤ 1/x^2+1/y^2 := by
    rw [show 2/(x*y) = 2*(1/x)*(1/y) by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm],
      ← one_pow 2 (M := ℝ),← div_pow,← div_pow]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (1/x+1/y)],by linarith [sq_nonneg (1/x-1/y)]⟩
  exact aux _ _

theorem point_cross (m : ℤ) (hu : |u| ≤ h) (hs : |s| ≤ h) (hh : h ≤ 1/4) :
    |fringe m u-s*(light (m-1) u-light (m+1) u) -
      (u-s)*(spike (m-1)-spike (m+1)) - u^2*profile m| ≤
      18*h*pairWeight m*u^2 := by
  have b : |light 0 u-1| ≤ 2*h :=
    (central (hu.trans hh)).trans (by nlinarith [sq_abs u,abs_nonneg u])
  have hp := (abs_nonneg _).trans hu
  have e := mul_le_mul b (profile_bound m) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at e
  have r := abs_le.mp (point_flux (m-1) hu hs hh)
  have l := abs_le.mp (point_flux (m+1) hu hs hh)
  have r₁ := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (sq_nonneg u)
  have r₂ := mul_le_mul_of_nonneg_left (abs_le.mp e).2 (sq_nonneg u)
  rw [difference]
  unfold flux at r l
  unfold profile pairWeight at r₁ r₂ ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms profile_kernel
#print axioms point_cross
end
end Passive.Aperture
