import Passive.DiskAGM

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b c d : ℝ}

theorem scale_agm (p : 0 < c) (a b : ℝ) : agm (c*a) (c*b) = c * agm a b := by
  rw [agm,agm,P_scale p]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem P_antitone (p : 0 < a) (q : 0 < b) (h : a ≤ c) (k : b ≤ d) : P c d ≤ P a b := by
  apply integral_mono (finite (p.trans_le h) (q.trans_le k)).integrableOn (finite p q).integrableOn
  intro x
  apply inv_anti₀ (by positivity : 0 < √((x^2+a^2)*(x^2+b^2)))
  apply sqrt_le_sqrt
  exact mul_le_mul (add_le_add le_rfl (pow_le_pow_left₀ p.le h 2))
    (add_le_add le_rfl (pow_le_pow_left₀ q.le k 2)) (by positivity) (by positivity)

theorem P_positive (p : 0 < a) (q : 0 < b) : 0 < P a b := by
  have r : 0 < max a b := p.trans_le (le_max_left ..)
  have j := P_antitone p q (le_max_left a b) (le_max_right a b)
  rw [diag r] at j
  exact lt_of_lt_of_le (by positivity) j

theorem agm_mono (p : 0 < a) (q : 0 < b) (h : a ≤ c) (k : b ≤ d) :
    agm a b ≤ agm c d :=
  div_le_div_of_nonneg_left pi_pos.le (mul_pos (by norm_num) (P_positive (p.trans_le h) (q.trans_le k)))
    (mul_le_mul_of_nonneg_left (P_antitone p q h k) (by norm_num))

theorem agm_pos (p : 0 < a) (q : 0 < b) : 0 < agm a b :=
  div_pos pi_pos (mul_pos (by norm_num) (P_positive p q))

theorem log_agm_upper (p : 0 < a) (q : 0 < b) (r : 0 < c) (s : 0 < d) :
    log (agm a b) - log (agm c d) ≤ max (log a-log c) (log b-log d) := by
  let x := max (log a-log c) (log b-log d)
  have g : a ≤ exp x*c := by
    rw [← log_le_log_iff p (by positivity),log_mul (exp_pos x).ne' r.ne',log_exp]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  have j : b ≤ exp x*d := by
    rw [← log_le_log_iff q (by positivity),log_mul (exp_pos x).ne' s.ne',log_exp]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  have u := log_le_log (agm_pos p q) (agm_mono p q g j)
  rw [scale_agm (exp_pos x),log_mul (exp_pos x).ne' (agm_pos r s).ne',log_exp] at u
  exact sub_le_iff_le_add.mpr u

theorem log_agm_interval (p : 0 < a) (q : 0 < b) (r : 0 < c) (s : 0 < d) :
    min (log a-log c) (log b-log d) ≤ log (agm a b) - log (agm c d) ∧
    log (agm a b) - log (agm c d) ≤ max (log a-log c) (log b-log d) := by
  refine ⟨?_,log_agm_upper p q r s⟩
  have h := log_agm_upper r s p q
  rcases max_choice (log c-log a) (log d-log b) with e|e
  · rw [e] at h; exact (min_le_left ..).trans (by linarith)
  · rw [e] at h; exact (min_le_right ..).trans (by linarith)

#print axioms log_agm_interval
end
end Passive.Period
