import Passive.SweepLog

namespace Passive.Sweep
noncomputable section
open Real
variable {w : ℂ} {t : ℝ}

theorem factor_est (hw : ‖w‖ = 1) (ht : 0 ≤ t) (h : t ≤ 1) :
    ‖1-w‖ ≤ 2*‖1-t*w‖ ∧ ‖1-t*w‖ ≤ 2 := by
  have a : ‖(t:ℂ)*w‖ = t := by
    rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have b := norm_sub_norm_le (1:ℂ) ((t:ℂ)*w)
  have c := norm_sub_le (1:ℂ) ((t:ℂ)*w)
  rw [norm_one,a] at b c
  have d := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) ((t:ℂ)*w) w
  rw [← sub_one_mul,norm_mul,hw,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)] at d
  rw [Complex.ofReal_one] at d
  constructor <;> linarith

theorem radial_est (hw : ‖w‖ = 1) (ht : 0 ≤ t) (h : t ≤ 1) (x : ℝ) :
    ‖den w x‖ ≤ 4*‖den (t*w) x‖ ∧ ‖den (t*w) x‖ ≤ 4 := by
  have e (y) := factor_est (w := w*phase y) (by rw [norm_mul,hw,unit_phase,one_mul]) ht h
  rw [factor,factor,norm_mul,norm_mul,mul_assoc,mul_assoc]
  constructor
  · convert mul_le_mul (e x).1 (e (-x)).1 (norm_nonneg _) (by positivity) using 1
    ring
  · exact (mul_le_mul (e x).2 (e (-x)).2 (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem log_bound (hw : ‖w‖ = 1) (ht : 0 ≤ t) (h : t ≤ 1) {x : ℝ}
    (hx : 0 < ‖den w x‖) :
    |log ‖den (t*w) x‖| ≤ log 4 + |log ‖den w x‖| := by
  obtain ⟨a,b⟩ := radial_est hw ht h x
  have p : 0 < ‖den (t*w) x‖ := by linarith
  have q := log_le_log hx a
  rw [log_mul (by norm_num) p.ne'] at q
  rw [abs_le]
  constructor <;> linarith [log_le_log p b,abs_nonneg (log ‖den w x‖),neg_le_abs (log ‖den w x‖)]

#print axioms log_bound
end
end Passive.Sweep
