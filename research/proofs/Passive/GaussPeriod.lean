import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set Filter Topology
variable {a b c : ℝ}

def weight (a b x : ℝ) := (√((x^2+a^2)*(x^2+b^2)))⁻¹
def P (a b : ℝ) := ∫ x in Ioi (0:ℝ), weight a b x

theorem pos (ha : 0 < a) (hb : 0 < b) (x : ℝ) : 0 < weight a b x := by
  unfold weight
  positivity

theorem bound (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    weight a b x ≤ (1+(a^2)⁻¹+(b^2)⁻¹)*(1+x^2)⁻¹ := by
  let M := 1+(a^2)⁻¹+(b^2)⁻¹
  have m : 1 ≤ M := by unfold M; linarith [inv_pos.mpr (pow_pos ha 2),inv_pos.mpr (pow_pos hb 2)]
  have e (y : ℝ) (p : 0 < y) (q : (y^2)⁻¹ ≤ M) :
      (x^2+y^2)⁻¹ ≤ M*(1+x^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+x^2),
      ← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < x^2+y^2)]
    have r := mul_le_mul_of_nonneg_right q (sq_nonneg y)
    rw [inv_mul_cancel₀ (pow_pos p 2).ne'] at r
    linarith [mul_le_mul_of_nonneg_right m (sq_nonneg x)]
  unfold weight
  rcases le_total (x^2+a^2) (x^2+b^2) with h|h
  · refine le_trans ?_ (e a ha (by unfold M; linarith [inv_pos.mpr (pow_pos hb 2)]))
    exact inv_anti₀ (by positivity) (le_sqrt_of_sq_le (by
      rw [pow_two (_+_)]; exact mul_le_mul_of_nonneg_left h (by positivity)))
  refine le_trans ?_ (e b hb (by unfold M; linarith [inv_pos.mpr (pow_pos ha 2)]))
  exact inv_anti₀ (by positivity) (le_sqrt_of_sq_le (by
    rw [pow_two (_+_)]; exact mul_le_mul_of_nonneg_right h (by positivity)))

theorem finite (ha : 0 < a) (hb : 0 < b) : Integrable (weight a b) := by
  apply (integrable_inv_one_add_sq.const_mul (1+(a^2)⁻¹+(b^2)⁻¹)).mono'
  · exact (show Continuous (weight a b) by
      unfold weight; apply Continuous.inv₀ (by fun_prop); intro; positivity).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [norm_eq_abs,abs_of_pos (pos ha hb x)]
    exact bound ha hb x

theorem P_scale (hc : 0 < c) (a b : ℝ) : P (c*a) (c*b) = c⁻¹*P a b := by
  have g := integral_comp_mul_left_Ioi (weight (c*a) (c*b)) 0 hc
  rw [mul_zero,smul_eq_mul] at g
  have f (x : ℝ) : weight (c*a) (c*b) (c*x) = (c^2)⁻¹*weight a b x := by
    rw [weight,weight,show ((c*x)^2+(c*a)^2)*((c*x)^2+(c*b)^2) =
      (c^2)^2*((x^2+a^2)*(x^2+b^2)) by ring,sqrt_mul (by positivity),sqrt_sq (sq_nonneg c),
      mul_inv]
  simp_rw [f] at g
  rw [integral_const_mul,← inv_pow,sq,mul_assoc] at g
  exact (mul_left_cancel₀ (inv_ne_zero hc.ne') g).symm

#print axioms finite
#print axioms P_scale
end
end Passive.Period
