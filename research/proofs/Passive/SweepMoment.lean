import Passive.SweepSeries

namespace Passive.Sweep
noncomputable section
open MeasureTheory Real Cosine
variable {r : ℂ}

theorem series_cont (hr : ‖r‖ < 1) : Continuous (series r) := by
  have q (x) : den r x ≠ 0 := by
    rw [factor]
    exact mul_ne_zero (nonzero hr _) (nonzero hr _)
  have g : Continuous (den r) := by unfold den; fun_prop
  exact Complex.continuous_re.comp (continuous_const.div g q)

theorem moment (hr : ‖r‖ < 1) (n : ℕ) :
    (∫ x, series r x.val * wave n x.val ∂angles) = (r^n).re := by
  let f := fun j (x : Phase) => 2*(r^j).re*(wave j x.val * wave n x.val)
  have i (j) : Integrable (f j) angles := int _ (by unfold f wave; fun_prop)
  have b : Summable fun j => ∫ x, ‖f j x‖ ∂angles := by
    apply ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left 2).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro j
    have q (x : Phase) : ‖f j x‖ ≤ 2*‖r‖^j := by
      unfold f
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine le_trans (mul_le_of_le_one_right (by positivity)
        (mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))) ?_
      rw [← norm_pow]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    have h := integral_mono (i j).norm (integrable_const (2*‖r‖^j)) q
    simpa using h
  have g := hasSum_integral_of_summable_integral_norm i b
  have value (x : Phase) :
      (∑' j, f j x) = series r x.val * wave n x.val + wave n x.val := by
    simpa only [f,mul_assoc,add_mul,one_mul] using
      ((sum hr x.val).mul_right (wave n x.val)).tsum_eq
  have coeff (j : ℕ) :
      (∫ x, f j x ∂angles) = if j = n then (r^n).re + (if n = 0 then 1 else 0) else 0 := by
    unfold f
    rw [integral_const_mul,wave_pair]
    by_cases e : j = n
    · subst j
      by_cases a : n = 0
      · simp [a]; norm_num
      · simp [a]; ring
    simp [e]
  simp_rw [value,coeff] at g
  have eq := g.unique (hasSum_ite_eq n _)
  have c := series_cont hr
  rw [integral_add (int _ (by unfold wave; fun_prop)) (int _ (by unfold wave; fun_prop)),
    wave_mean] at eq
  exact add_right_cancel eq

theorem normalized (hr : ‖r‖ < 1) : (∫ x, series r x.val ∂angles) = 1 := by
  simpa [wave] using moment hr 0

#print axioms moment
#print axioms normalized
end
end Passive.Sweep
