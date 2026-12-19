import Passive.SweepOuter

namespace Passive.Sweep
noncomputable section
open Real Arc MeasureTheory
variable {u x r s : ℝ}

def testLog (x t : ℝ) := log |x-t|

theorem real_norm (p : 0 ≤ s) (l : s < 1) : ‖(s:ℂ)‖ < 1 := by
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

theorem outside (l : -1 < u) (g : u < x) (y : ℝ) :
    testLog x (point (-1) u y) =
    log ((u+1)/4/shrink (depth u x)) + log ‖den (shrink (depth u x)) y‖ := by
  obtain ⟨a,b,_⟩ := depth_range l g
  obtain ⟨j,k⟩ := shrink_range a b
  have m : 0 < (u+1)/4/shrink (depth u x) := div_pos (by linarith) j
  have h : 0 < distSq (shrink (depth u x)) (cos y) := by
    unfold distSq
    nlinarith [cos_le_one y,sq_pos_of_ne_zero (sub_ne_zero.mpr k.ne)]
  rw [testLog,outer_scale l g,abs_of_pos (mul_pos m h),log_mul m.ne' h.ne',
    show den (shrink (depth u x)) y = ((distSq (shrink (depth u x)) (cos y):ℝ):ℂ) by
      unfold distSq den; push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]

theorem den_log_cont {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous (fun y : Phase => log ‖den w y.val‖) := by
  have c : Continuous (fun y : Phase => den w y.val) := by unfold den; fun_prop
  exact c.norm.log fun y => norm_ne_zero_iff.mpr (by
    rw [factor]; exact mul_ne_zero (nonzero hw _) (nonzero hw _))

theorem outside_integral (l : -1 < u) (g : u < x) (p : 0 ≤ r) (h : r < 1) :
    (∫ y, series r y.val * testLog x (point (-1) u y.val) ∂angles) =
      log ((u+1)/4/shrink (depth u x)) + 2*log (1-r*shrink (depth u x)) := by
  obtain ⟨a,b,_⟩ := depth_range l g
  obtain ⟨j,k⟩ := shrink_range a b
  have hw := real_norm j.le k
  have hr := real_norm p h
  have c : Continuous (fun y : Phase => series r y.val) :=
    (series_cont hr).comp continuous_subtype_val
  have m := den_log_cont hw
  have e : logs (shrink (depth u x)) r = 2*log (1-r*shrink (depth u x)) := by
    have v : 0 < 1-r*shrink (depth u x) := sub_pos.mpr
      ((mul_le_of_le_one_right p k.le).trans_lt h)
    rw [logs,Complex.conj_ofReal,mul_comm,← Complex.ofReal_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,two_mul]
  simp_rw [outside l g,mul_add]
  rw [integral_add ((int _ c).mul_const _) (int _ (by fun_prop)),
    integral_mul_const,normalized hr,one_mul,log_moment hw hr,e]

#print axioms outside_integral
end
end Passive.Sweep
