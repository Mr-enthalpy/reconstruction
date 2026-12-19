import Passive.PixelIntegral
import Mathlib.Analysis.Real.Pi.Bounds

namespace Passive.Aperture
noncomputable section
open Real
variable {u x : ℝ}

def curvature := π^2/3

theorem sinc_cubic (hx : |x| ≤ 1) :
    |sinc x - (1-x^2/6)| ≤ |x|^3*(5/96) := by
  by_cases p : x = 0
  · simp [p]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr p)
  rw [← abs_mul,mul_sub,sinc_of_ne_zero p,mul_div_cancel₀ _ p,
    show x*(1-x^2/6)=x-x^3/6 by ring,← mul_assoc,← pow_succ']
  exact sin_bound hx

theorem sinc_square (hx : |x| ≤ 1) :
    |(sinc x)^2 - 1 + x^2/3| ≤ |x|^3*(5/48)+x^4/24 := by
  have h : |sinc x-1| ≤ x^2/4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans (abs_sinc_le_one x)))]
    have a := (abs_le.mp (sinc_cubic hx)).1
    have b : |x|^3 ≤ x^2 := by
      rw [pow_succ,sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) hx
    linarith [sq_nonneg x]
  have j := mul_le_mul (sinc_cubic hx) ((abs_add_le (sinc x) 1).trans
    (show |sinc x|+|1| ≤ 2 by rw [abs_one]; linarith [abs_sinc_le_one x]))
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at j
  have b := mul_le_mul_of_nonneg_right h (show 0 ≤ x^2/6 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ x^2/6 by positivity)] at b
  rw [← abs_mul,abs_of_nonneg (show 0 ≤ x^2/6 by positivity)] at b
  exact abs_le.mpr ⟨by linarith [(abs_le.mp j).1,(abs_le.mp b).2],
    by linarith [(abs_le.mp j).2,(abs_le.mp b).1]⟩

theorem sinc_bounds (hu : |u| ≤ 1/4) :
    |light 0 u-1| ≤ 5*u^2 ∧ |light 0 u-1+curvature*u^2| ≤ 9/2*|u| *u^2 := by
  have a : |u*π| ≤ 1 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul hu pi_le_four pi_pos.le (by norm_num : (0:ℝ) ≤ 1/4)]
  have p : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  have q : π^3 ≤ 32 := by nlinarith [mul_le_mul p pi_lt_d2.le pi_pos.le (by norm_num)]
  have r : π^4 ≤ 100 := by nlinarith [pow_le_pow_left₀ (sq_nonneg _) p 2]
  simp only [light,field,Int.cast_zero,add_zero,curvature]
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr (by simpa [light,field] using light_le 0 u))]
    linarith [sinc_sq _ a,mul_le_mul_of_nonneg_left p (sq_nonneg u)]
  · have s := sinc_square a
    rw [abs_mul,abs_of_pos pi_pos,mul_pow,mul_pow,mul_pow] at s
    have j : u^4 ≤ |u|^3/4 := by
      have t := mul_le_mul_of_nonneg_left hu (pow_nonneg (abs_nonneg u) 3)
      rw [← pow_succ,show |u|^4 = u^4 by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at t
      linarith
    rw [show π^2/3*u^2 = u^2*π^2/3 by ring]
    apply s.trans
    have w := mul_le_mul_of_nonneg_left q (pow_nonneg (abs_nonneg u) 3)
    have y := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ u^4)
    rw [show |u|^3=|u| *u^2 by rw [pow_succ',sq_abs]] at w j ⊢
    linarith [show 0 ≤ |u| *u^2 by positivity]

#print axioms sinc_bounds
end
end Passive.Aperture
