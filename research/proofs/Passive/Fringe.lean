import Passive.Envelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The same-band fields differ by a shift of two diffraction orders.
No division by a vanishing field or order index is needed. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Real

def field (j : ℤ) (u : ℝ) := Real.sinc ((u+j)*π)
def light (j : ℤ) (u : ℝ) := (field j u)^2
def spike (j : ℤ) : ℝ := if j = 0 then 1 else 0
def fringe (m : ℤ) (u : ℝ) := 2*field (m-1) u*field (m+1) u

theorem sin_field (j : ℤ) (u : ℝ) :
    ((u+j)*field j u)*π = Real.sin ((u+j)*π) := by
  unfold field
  rw [mul_right_comm]
  by_cases hz : (u+(j:ℝ))*π = 0
  · rw [hz,zero_mul,sin_zero]
  rw [sinc_of_ne_zero hz,mul_div_cancel₀ _ hz]

theorem weighted (j : ℤ) (u : ℝ) :
    (u+j)*field j u = (-1:ℝ)^j*(u*field 0 u) := by
  apply mul_right_cancel₀ Real.pi_ne_zero
  rw [sin_field,mul_assoc,show (u*field 0 u)*π = Real.sin (u*π) by
    simpa using sin_field 0 u,add_mul,sin_add_int_mul_pi]

theorem periodic (m : ℤ) (u : ℝ) :
    (u+↑(m-1))*field (m-1) u = (u+↑(m+1))*field (m+1) u := by
  rw [weighted,weighted,show m+1=m-1+2 by omega,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  norm_num

theorem difference (m : ℤ) (u s : ℝ) :
    fringe m u-s*(light (m-1) u-light (m+1) u) =
      (u+↑(m-1)-s)*light (m-1) u-(u+↑(m+1)-s)*light (m+1) u := by
  have p := periodic m u
  have h := congrArg (fun x => x*(field (m-1) u+field (m+1) u)) p
  dsimp only at h
  unfold fringe light
  push_cast at h ⊢
  linarith

theorem squared (j : ℤ) (u : ℝ) :
    (u+j)^2*light j u = u^2*light 0 u := by
  have h : ((-1:ℝ)^j)^2 = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]
    norm_num
  unfold light
  rw [← mul_pow,weighted,mul_pow,h,one_mul,mul_pow]

theorem light_le (k : ℤ) (u : ℝ) : light k u ≤ 1 := by
  have p : |field k u| ≤ 1 := Real.abs_sinc_le_one _
  unfold light
  nlinarith [sq_abs (field k u),abs_nonneg (field k u)]

theorem sinc_sq (x : ℝ) (h : |x| ≤ 1) : 1-(Real.sinc x)^2 ≤ x^2/2 := by
  have g (y : ℝ) (p : 0 < y) (q : y ≤ 1) : 1-(Real.sinc y)^2 ≤ y^2/2 := by
    have b : 1-y^2/4 ≤ Real.sinc y := by
      rw [Real.sinc_of_ne_zero p.ne',le_div_iff₀ p]
      linarith [Real.sin_gt_sub_cube p q]
    nlinarith [sq_nonneg (Real.sinc y-1)]
  rcases lt_trichotomy x 0 with p|rfl|p
  · simpa using g (-x) (neg_pos.mpr p) (by rwa [abs_of_neg p] at h)
  · norm_num
  · exact g x p (by rwa [abs_of_pos p] at h)

theorem central {u : ℝ} (h : |u| ≤ 1/4) : |light 0 u-1| ≤ 8*u^2 := by
  have hp : |u*π| ≤ 1 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul h Real.pi_le_four pi_pos.le (by norm_num : (0:ℝ) ≤ 1/4)]
  have m : 1-light 0 u ≤ (u*π)^2/2 := by simpa [light,field] using sinc_sq _ hp
  have k : π^2 ≤ 16 := by nlinarith [Real.pi_le_four,Real.pi_pos]
  rw [abs_of_nonpos (sub_nonpos.mpr (light_le _ _))]
  linarith [mul_le_mul_of_nonneg_left k (sq_nonneg u)]

#print axioms difference
#print axioms central
end
end Passive.Aperture
