import Passive.GaussEven
import Passive.GaussJacobian

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b : ℝ}

theorem mean (ha : 0 < a) (hb : 0 < b) : P ((a+b)/2) (√(a*b)) = P a b := by
  have d (x) (h : x ∈ Ioi (0:ℝ)) := (gauss_deriv (a*b) (show 0 < x from h)).hasDerivWithinAt
    (s := Ioi (0:ℝ))
  have m := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d
    (gauss_inj (mul_pos ha hb)) (weight ((a+b)/2) (√(a*b)))
  rw [gauss_image (mul_pos ha hb),setIntegral_univ,whole (by positivity) (by positivity)] at m
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [m,P,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => transform ha hb hx

theorem P_bounds (ha : 0 < a) (h : a ≤ 1) :
    π/2 ≤ P 1 a ∧ P 1 a ≤ a⁻¹*(π/2) := by
  have t : IntegrableOn (weight 1 a) (Ioi 0) := (finite zero_lt_one ha).integrableOn
  have j : a^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ ha.le h 2
  have l : P 1 1 ≤ P 1 a := by
    apply integral_mono (finite zero_lt_one zero_lt_one).integrableOn t
    intro x
    exact inv_anti₀ (by positivity : 0 < √((x^2+(1:ℝ)^2)*(x^2+a^2)))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl j) (by positivity)))
  have u : P 1 a ≤ P a a := by
    apply integral_mono t (finite ha ha).integrableOn
    intro x
    exact inv_anti₀ (by positivity : 0 < √((x^2+a^2)*(x^2+a^2)))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (add_le_add le_rfl j) (by positivity)))
  simpa only [diag ha,diag zero_lt_one,inv_one,one_mul] using And.intro l u

#print axioms mean
#print axioms P_bounds
end
end Passive.Period
