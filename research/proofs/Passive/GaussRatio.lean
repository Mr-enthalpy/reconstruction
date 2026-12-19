import Passive.GaussDouble
import Passive.GaussLog

namespace Passive.Period
noncomputable section
open Real
variable {r : ℝ}

theorem bracket (p : 0 < r) (q : r < 1) :
    2*comp r*(-log (cross r)) ≤ ratio r ∧ ratio r ≤ 2*(-log (cross r)+1+π) := by
  obtain ⟨a,b⟩ := comp_bounds p q
  obtain ⟨c,d⟩ := cross_bounds p q
  obtain ⟨h,j⟩ := P_bounds a b.le
  obtain ⟨l,u⟩ := log_bounds c d
  have m : 0 < P 1 (comp r) := by linarith [pi_pos]
  have w : 0 ≤ -log (cross r) := neg_nonneg.mpr (log_nonpos c.le d.le)
  unfold ratio
  rw [le_div_iff₀ m,div_le_iff₀ m]
  constructor
  · refine (mul_le_mul_of_nonneg_left j (by positivity)).trans ?_
    rw [show 2*comp r*(-log (cross r))*((comp r)⁻¹*(π/2)) = π*(-log (cross r)) by
      field_simp]
    exact mul_le_mul_of_nonneg_left l pi_pos.le
  refine (mul_le_mul_of_nonneg_left u pi_pos.le).trans ?_
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ -log (cross r)+1+π by linarith [pi_pos])]

theorem ratio_log (p : 0 < r) (q : r < 1) :
    -log r-2*log 2-2 ≤ ratio r ∧ ratio r ≤ -log r+2+2*π := by
  obtain ⟨a,b⟩ := comp_bounds p q
  obtain ⟨c,d⟩ := cross_bounds p q
  obtain ⟨l,u⟩ := bracket p q
  have w : 0 ≤ -log (cross r) := neg_nonneg.mpr (log_nonpos c.le d.le)
  have j : 1-comp r ≤ cross r := by nlinarith [dual p]
  have k := log_le_sub_one_of_pos (inv_pos.mpr c)
  rw [log_inv] at k
  have t := mul_le_mul_of_nonneg_left k c.le
  rw [mul_sub,mul_inv_cancel₀ c.ne'] at t
  have z : log (cross r) = log 2 + log r/2 - log (1+r) := by
    rw [cross,log_div (by positivity) (by positivity),log_mul (by norm_num)
      (sqrt_pos.mpr p).ne',log_sqrt p.le]
  have f := log_le_log (by positivity : 0 < 1+r) (by linarith : 1+r ≤ 2)
  have g := log_nonneg (by linarith : 1 ≤ 1+r)
  constructor <;> linarith [mul_le_mul_of_nonneg_right j w]

#print axioms ratio_log
end
end Passive.Period
