import Passive.SweepLogSeries

namespace Passive.Sweep
noncomputable section
open Real Cosine MeasureTheory
variable {w r : ℂ}

theorem coeff_bound (w : ℂ) (j : ℕ) : |coeff w j| ≤ 2*‖w‖^j := by
  rcases j.eq_zero_or_pos with h|h
  · simp [h,coeff]
  have p : (1:ℝ) ≤ j := by exact_mod_cast h
  rw [coeff,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)),← norm_pow]
  exact (div_le_self (by positivity) p).trans
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num))

theorem log_moment (hw : ‖w‖ < 1) (hr : ‖r‖ < 1) :
    (∫ x, series r x.val * log ‖den w x.val‖ ∂angles) = logs w r := by
  let p := fun x : Phase => series r x.val
  have cp : Continuous p := (series_cont hr).comp continuous_subtype_val
  let f := fun j (x : Phase) => coeff w j * (p x * wave j x.val)
  have i (j) : Integrable (f j) angles := int _ (by unfold f wave; fun_prop)
  have b : Summable fun j => ∫ x, ‖f j x‖ ∂angles := by
    have q := ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left 2).mul_right
      (∫ x, |p x| ∂angles)
    apply q.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro j
    rw [← integral_const_mul]
    apply integral_mono (i j).norm (int _ (by fun_prop))
    intro x
    change ‖coeff w j * (p x * wave j x.val)‖ ≤ 2*‖w‖^j*|p x|
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul (coeff_bound _ _) (mul_le_of_le_one_right (abs_nonneg _)
      (abs_cos_le_one _)) (by positivity) (by positivity)
  have e := hasSum_integral_of_summable_integral_norm i b
  have val (x : Phase) : (∑' j, f j x) = p x * log ‖den w x.val‖ := by
    convert ((den_sum hw x.val).mul_left (p x)).tsum_eq using 2
    funext j
    unfold f
    ring
  have c (j : ℕ) : (∫ x, f j x ∂angles) = coeff w j * (r^j).re := by
    unfold f p
    rw [integral_const_mul,moment hr]
  simp_rw [val,c] at e
  exact e.unique (logs_sum hw hr.le)

theorem log_mean (hw : ‖w‖ < 1) :
    (∫ x, log ‖den w x.val‖ ∂angles) = 0 := by
  simpa [logs,series,den] using log_moment hw (r := 0) (by simp)

#print axioms log_moment
#print axioms log_mean
end
end Passive.Sweep
