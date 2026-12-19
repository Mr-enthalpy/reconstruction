import Passive.MomentSinc

namespace Passive.Aperture
noncomputable section
variable {u s v h : ℝ}

theorem tail_residual (hu : |u| ≤ h) (hs : |s| ≤ h) (hv : |v| ≤ h) (hh : h ≤ 1/4) :
    |u+s - (u+s+u*v)*light 0 u/(1+v)^2| ≤ 9*h^2 := by
  have p := (abs_nonneg _).trans hu
  have l : 3/4 ≤ 1+v := by linarith [(abs_le.mp hv).1]
  have d : 0 < 1+v := by linarith
  have m : |u/(1+v)| ≤ 2*h := by
    rw [abs_div,abs_of_pos d,div_le_iff₀ d]
    nlinarith
  have n : |s*(2+v)/(1+v)^2| ≤ 4*h := by
    rw [abs_div,abs_mul,abs_of_pos (by linarith : 0 < 2+v),abs_of_pos (by positivity :
      0 < (1+v)^2),div_le_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 2+v))
    rw [mul_comm 4,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p
    nlinarith [(abs_le.mp hv).2]
  have y : |light 0 u*v| ≤ h := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ light 0 u from sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (light_le 0 u)).trans hv
  have t := mul_le_mul y ((abs_add_le _ _).trans (add_le_add m n)) (abs_nonneg _) p
  rw [← abs_mul] at t
  have a : |1-light 0 u| ≤ 5*h^2 := by
    rw [abs_sub_comm]
    apply (sinc_bounds (hu.trans hh)).1.trans
    rw [← sq_abs u]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2) (by norm_num)
  have b := mul_le_mul ((abs_add_le _ _).trans (add_le_add hu hs)) a (abs_nonneg _) (by positivity)
  rw [← abs_mul] at b
  rw [show u+s - (u+s+u*v)*light 0 u/(1+v)^2 =
      (u+s)*(1-light 0 u)+light 0 u*v*(u/(1+v)+s*(2+v)/(1+v)^2) by field_simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add b t).trans (by
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg h),sq_nonneg h]))

def evenTerm (j : ℤ) : ℝ := if j = 0 then -curvature else weight j
def oddTerm (j : ℤ) : ℝ := if j = 0 then -curvature else -weight j
def fluxCorrection (u s : ℝ) (j : ℤ) := u*oddTerm j - s*evenTerm j

theorem flux_residual (j : ℤ) (hu : |u| ≤ h) (hs : |s| ≤ h) (hh : h ≤ 1/4) :
    |flux s j u - (u-s)*spike j - u^2*light 0 u*reciprocal j - u^2*fluxCorrection u s j| ≤
      9*h^2*weight j*u^2 := by
  have p := (abs_nonneg _).trans hu
  by_cases z : j = 0
  · subst j
    have a := (sinc_bounds (hu.trans hh)).2
    have b := mul_le_mul ((abs_sub u s).trans (add_le_add hu hs))
      (a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
        (by norm_num : (0:ℝ) ≤ 9/2)) (sq_nonneg u))) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b
    simp only [flux,spike,reciprocal,fluxCorrection,evenTerm,oddTerm,weight,if_true,Int.cast_zero,
      add_zero,mul_one,div_zero,mul_zero,sub_zero]
    convert b using 1 <;> ring_nf
  have r : (j:ℝ) ≠ 0 := by exact_mod_cast z
  have v : |u/(j:ℝ)| ≤ h := by
    rw [abs_div]
    exact (div_le_self (abs_nonneg _) (integer_gap z)).trans hu
  have q : 0 < 1+u/(j:ℝ) := by linarith [(abs_le.mp v).1]
  have a := mul_le_mul_of_nonneg_right (tail_residual hu hs v hh)
    (mul_nonneg (weight_pos j).le (sq_nonneg u))
  rw [← abs_of_nonneg (mul_nonneg (weight_pos j).le (sq_nonneg u)),← abs_mul,
    abs_of_nonneg (mul_nonneg (weight_pos j).le (sq_nonneg u))] at a
  rw [spike,if_neg z,mul_zero,sub_zero,tail_identity z,fluxCorrection,oddTerm,evenTerm,if_neg z,if_neg z]
  refine le_trans (le_of_eq ?_) (a.trans (le_of_eq (by ring)))
  congr 1
  have w : u+(j:ℝ) ≠ 0 := by
    intro e
    have y : 1+u/(j:ℝ) = 0 := by field_simp; linarith
    exact q.ne' y
  rw [weight,if_neg z,show 1+u/(j:ℝ)=(u+j)/(j:ℝ) by field_simp; ring]
  rw [show light j u = u^2*light 0 u/(u+j)^2 by
    rw [eq_div_iff (pow_ne_zero _ w),mul_comm]; exact squared j u]
  field_simp
  ring

#print axioms flux_residual
end
end Passive.Aperture
