import Passive.OvalAverage

namespace Passive.Ellipse
noncomputable section
open MeasureTheory Charge
open Real (log)
open scoped ComplexConjugate
variable {e s : ℝ}

def cross (e s : ℝ) (x : Angle) := -log ‖Oval.stretch e (w x) - s‖

theorem w_pair (x : Angle) : w x * conj (w x) = 1 := by
  rw [Complex.mul_conj',unit_w]; norm_num

theorem factor_cross (x : Angle) {z u : ℂ} (m : z+u = s) (l : z*u = e) :
    Oval.stretch e (w x)-s = w x * ((1-z*conj (w x))*(1-u*conj (w x))) := by
  unfold Oval.stretch
  rw [← m,← l]
  linear_combination (z+u-z*u*conj (w x)) * w_pair x

theorem cross_series (a : Range e s) (x : Angle) :
    HasSum (fun j : ℕ => P e s j * co j x / j) (cross e s x) := by
  obtain ⟨z,u,m,l,p,q⟩ := root_pair a
  have h {v : ℂ} (r : ‖v‖ ≤ 65/256) : ‖v*conj (w x)‖ < 1 := by
    rw [norm_mul,Complex.norm_conj,unit_w,mul_one]; linarith
  have n {v : ℂ} (r : ‖v‖ < 1) : ‖1-v‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact sub_ne_zero.mpr (fun t => by rw [← t,norm_one] at r; exact lt_irrefl _ r)
  have b := ((power_log (h p)).add (power_log (h q))).neg
  rw [cross,factor_cross x m l,norm_mul,unit_w,one_mul,norm_mul,Real.log_mul (n (h p)) (n (h q))]
  convert b using 1
  funext j
  have g := congrArg Complex.re (show (P e s j:ℂ)*conj (w x ^ j) =
      (z*conj (w x))^j+(u*conj (w x))^j by rw [powers m l,map_pow,mul_pow,mul_pow,add_mul])
  simp only [Complex.re_ofReal_mul,Complex.conj_re,Complex.add_re] at g
  unfold co
  rw [g]
  ring

theorem cross_tail (a : Range e s) (x : Angle) :
    HasSum (fun j : ℕ => P e s (j+1) * co (j+1) x / (j+1:ℕ)) (cross e s x) := by
  simpa only [Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero] using
    (hasSum_nat_add_iff' 1).mpr (cross_series a x)

theorem cross_bound (a : Range e s) (x : Angle) (j : ℕ) :
    ‖P e s (j+1)*co (j+1) x / (j+1:ℕ)‖ ≤ 2*(65/256:ℝ)^j := by
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ (j+1:ℕ))]
  apply (div_le_self (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).trans
  exact ((mul_le_of_le_one_right (abs_nonneg _) (co_le _ _)).trans (bound a _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))
      (by norm_num))

#print axioms cross_series
#print axioms cross_bound
end
end Passive.Ellipse
