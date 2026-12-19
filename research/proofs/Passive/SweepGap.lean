import Passive.SweepLog

namespace Passive.Sweep
noncomputable section
open Real
variable {R h : ℝ}

def jump (h : ℝ) := log (1+h)-log (1-h)
def gap (R h : ℝ) := jump (R*h)-R*jump h

theorem gap_series (a : 1 ≤ R) (p : 0 ≤ h) (l : R*h < 1) :
    HasSum (fun j : ℕ => 2*(1/(2*(j:ℝ)+1))*(R^(2*j+1)-R)*h^(2*j+1)) (gap R h) := by
  have q : 0 ≤ R := by linarith
  have g := hasSum_log_sub_log_of_abs_lt_one
    (show |R*h| < 1 by rwa [abs_of_nonneg (mul_nonneg q p)])
  have e := hasSum_log_sub_log_of_abs_lt_one
    (show |h| < 1 by rw [abs_of_nonneg p]; exact (le_mul_of_one_le_left p a).trans_lt l)
  unfold gap jump
  convert g.sub (e.mul_left R) using 1
  funext j
  dsimp only
  rw [mul_pow]
  ring

theorem gap_cubic (a : 1 ≤ R) (p : 0 ≤ h) (l : R*h < 1) :
    2/3*(R^3-R)*h^3 ≤ gap R h := by
  let f := fun j : ℕ => 2*(1/(2*(j:ℝ)+1))*(R^(2*j+1)-R)*h^(2*j+1)
  have nn (j) : 0 ≤ f j := by
    have e : R ≤ R^(2*j+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ a)
    unfold f
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr e)) (by positivity)
  have e := gap_series a p l
  have u : f 1 ≤ gap R h := by
    rw [← e.tsum_eq]
    exact e.summable.le_tsum 1 (fun j _ => nn j)
  norm_num [f] at u
  linarith

theorem gap_pos (a : 1 ≤ R) (p : 0 ≤ h) (l : R*h < 1) : 0 ≤ gap R h := by
  have e : R ≤ R^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sq_nonneg R)]
  exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr e)) (by positivity))
    (gap_cubic a p l)

#print axioms gap_cubic
#print axioms gap_pos
end
end Passive.Sweep
