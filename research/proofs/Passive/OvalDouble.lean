import Passive.OvalCayley

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable {x y z : ℝ}

theorem clipped_mean (n : ℕ) (a : Box x) (b : Box y) (c : 0 ≤ z) (h : x*y ≤ z^2) :
    2 * -log (max (exp (-(n:ℝ))) z) ≤
      -log (max (exp (-((2*n:ℕ):ℝ))) x) - log (max (exp (-((2*n:ℕ):ℝ))) y) := by
  push_cast
  rw [show -(2*(n:ℝ)) = -(n:ℝ) + -(n:ℝ) by ring,exp_add,← sq]
  let r := exp (-(n:ℝ))
  have p : 0 < r := exp_pos _
  have q : r ≤ 1 := exp_le_one_iff.mpr (by simp)
  have f : (max (r^2) x) * (max (r^2) y) ≤ (max r z)^2 := by
    have j := pow_le_pow_left₀ p.le (le_max_left r z) 2
    have k : r^2 ≤ 1 := by nlinarith
    rcases le_total x (r^2) with g|g
    · rw [max_eq_left g]
      exact (mul_le_of_le_one_right (sq_nonneg r) (max_le k (by linarith [b.2]))).trans j
    rw [max_eq_right g]
    rcases le_total y (r^2) with u|u
    · rw [max_eq_left u]
      exact (mul_le_of_le_one_left (sq_nonneg r) (by linarith [a.2])).trans j
    rw [max_eq_right u]
    exact h.trans (pow_le_pow_left₀ c (le_max_right r z) 2)
  have l := (pow_pos p 2).trans_le (le_max_left _ x)
  have u := (pow_pos p 2).trans_le (le_max_left _ y)
  have e := log_le_log (mul_pos l u) f
  rw [log_mul l.ne' u.ne',log_pow] at e
  push_cast at e
  change 2 * -log (max r z) ≤ -log (max (r^2) x) - log (max (r^2) y)
  linarith

#print axioms clipped_mean
end
end Passive.Ellipse.Rim
