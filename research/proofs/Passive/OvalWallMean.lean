import Passive.OvalWall
import Passive.OvalCancel

namespace Passive.Ellipse
noncomputable section
open MeasureTheory Charge
variable {e r : ℝ}

def modeCost (e : ℝ) (ν : Measure Angle) (j : ℕ) :=
  ((1+e^j)*(cosMean ν j)^2+(1-e^j)*(sinMean ν j)^2)/j

def smoothCost (e r : ℝ) (ν : Measure Angle) :=
  ∫ z, wall e r z.1 z.2 ∂ν.prod ν

theorem mode_nonneg (l : 0 ≤ e) (u : e ≤ 1) (ν : Measure Angle) (j : ℕ) :
    0 ≤ modeCost e ν j := by
  have a := sub_nonneg.mpr (pow_le_one₀ l u (n := j))
  unfold modeCost
  positivity

theorem pair_bound (l : 0 ≤ e) (u : e ≤ 1) (x y : Angle) (j : ℕ) :
    |pairTerm e j x y| ≤ 2 := by
  rcases j.eq_zero_or_pos with h|h
  · simp [h,pairTerm]
  have a := pow_nonneg l j
  have b := pow_le_one₀ l u (n := j)
  have c := mul_le_one₀ (co_le j x) (abs_nonneg _) (co_le j y)
  have d := mul_le_one₀ (si_le j x) (abs_nonneg _) (si_le j y)
  rw [pairTerm,abs_div,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  apply (div_le_self (abs_nonneg _) (by exact_mod_cast h : (1:ℝ) ≤ j)).trans
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+e^j),
    abs_of_nonneg (sub_nonneg.mpr b)]
  linarith [mul_le_of_le_one_right (show 0 ≤ 1+e^j by positivity) c,
    mul_le_of_le_one_right (sub_nonneg.mpr b) d]

variable (ν : Measure Angle) [IsProbabilityMeasure ν]

theorem mode_integral (e : ℝ) (j : ℕ) :
    (∫ z, pairTerm e j z.1 z.2 ∂ν.prod ν) = modeCost e ν j := by
  unfold pairTerm modeCost cosMean sinMean
  rw [integral_div,integral_add (integ (by fun_prop)) (integ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_prod_mul (co j) (co j),
    integral_prod_mul (si j) (si j),sq,sq]

theorem smooth_sum (l : 0 ≤ e) (u : e ≤ 1) (p : 0 ≤ r) (q : r < 1) :
    HasSum (fun j => r^j*modeCost e ν j) (smoothCost e r ν) := by
  let F (j : ℕ) (z : Angle × Angle) := r^j*pairTerm e j z.1 z.2
  have b (j : ℕ) (z) : ‖F j z‖ ≤ r^j*2 := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p j)]
    exact mul_le_mul_of_nonneg_left (pair_bound l u _ _ _) (pow_nonneg p j)
  have c (j) : Continuous (F j) := by unfold F pairTerm; fun_prop
  have t := sum_avg (μ := ν.prod ν) c ((summable_geometric_of_lt_one p q).mul_right 2)
    b (f := fun z => wall e r z.1 z.2) (fun z => wall_series l u p q z.1 z.2)
  simpa only [F,integral_const_mul,mode_integral,smoothCost] using t

#print axioms smooth_sum
end
end Passive.Ellipse
