import Passive.SweepSupport
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Passive.Sweep
noncomputable section
open Real Cosine
open scoped ComplexConjugate
variable {w r : ℂ}

def logs (w r : ℂ) := log ‖1-w*r‖ + log ‖1-w*conj r‖
def coeff (w : ℂ) (j : ℕ) := -2*(w^j).re / j

theorem inside_mul (hw : ‖w‖ < 1) (hr : ‖r‖ ≤ 1) : ‖w*r‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hr) hw

theorem sub_ne (hw : ‖w‖ < 1) (hr : ‖r‖ ≤ 1) : 1-w*r ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have e := inside_mul hw hr
  rw [← h,norm_one] at e
  exact (lt_irrefl _ e)

theorem logs_sum (hw : ‖w‖ < 1) (hr : ‖r‖ ≤ 1) :
    HasSum (fun j => coeff w j * (r^j).re) (logs w r) := by
  have a := Complex.hasSum_taylorSeries_neg_log (inside_mul hw hr)
  have b := Complex.hasSum_taylorSeries_neg_log (inside_mul hw
    (show ‖conj r‖ ≤ 1 by simpa))
  have c := Complex.reCLM.hasSum (a.add b).neg
  simp only [Complex.reCLM_apply,Complex.neg_re,Complex.add_re,Complex.log_re,neg_add,
    neg_neg] at c
  unfold logs
  convert c using 1
  funext j
  simp only [coeff,mul_pow,← map_pow,Complex.div_natCast_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase,← Complex.exp_conj]

theorem den_sum (hw : ‖w‖ < 1) (x : ℝ) :
    HasSum (fun j => coeff w j * wave j x) (log ‖den w x‖) := by
  have h := logs_sum hw (unit_phase x).le
  have p (j : ℕ) : (phase x ^ j).re = wave j x := by
    unfold phase wave
    rw [← Complex.exp_nat_mul,← Complex.exp_ofReal_mul_I_re]
    push_cast
    rw [mul_assoc]
  simp_rw [p,logs,phase_conj] at h
  rw [factor,norm_mul,log_mul (norm_ne_zero_iff.mpr (nonzero hw _))
    (norm_ne_zero_iff.mpr (nonzero hw _))]
  exact h

#print axioms logs_sum
#print axioms den_sum
end
end Passive.Sweep
