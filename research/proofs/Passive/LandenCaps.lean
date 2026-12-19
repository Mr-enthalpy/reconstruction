import Passive.OvalConvex

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable {x y : ℝ}

def costD (n : ℕ) (d : ℝ) := -log (max (exp (-(n:ℝ))) d)

theorem split_cap (n : ℕ) (a : Box x) (b : Box y) :
    costD n (x*y) ≤ costD n x + costD n y ∧
    costD n x + costD n y ≤ costD (2*n) (x*y) := by
  let r := exp (-(n:ℝ))
  have p : 0 < r := exp_pos _
  have q : r ≤ 1 := exp_le_one_iff.mpr (by simp)
  have m : max (r^2) (x*y) ≤ max r x * max r y :=
    max_le (by rw [sq]; exact mul_le_mul (le_max_left ..) (le_max_left ..) p.le (p.le.trans (le_max_left ..)))
      (mul_le_mul (le_max_right ..) (le_max_right ..) b.1 (a.1.trans (le_max_right ..)))
  have v : max r x * max r y ≤ max r (x*y) := by
    rcases le_total x r with g|g
    · rw [max_eq_left g]
      exact (mul_le_of_le_one_right p.le (max_le q (by linarith [b.2]))).trans (le_max_left ..)
    rw [max_eq_right g]
    rcases le_total y r with u|u
    · rw [max_eq_left u]
      exact (mul_le_of_le_one_left p.le (by linarith [a.2])).trans (le_max_left ..)
    rw [max_eq_right u]
    exact le_max_right ..
  have l := p.trans_le (le_max_left r x)
  have u := p.trans_le (le_max_left r y)
  unfold costD
  push_cast
  rw [show -(2*(n:ℝ)) = -(n:ℝ)+ -(n:ℝ) by ring,exp_add,← sq,← neg_add,← log_mul (x := max (exp (-(n:ℝ))) x) (y := max (exp (-(n:ℝ))) y) l.ne' u.ne']
  exact ⟨neg_le_neg (log_le_log (mul_pos l u) v),
    neg_le_neg (log_le_log ((pow_pos p 2).trans_le (le_max_left ..)) m)⟩

def distR {I : Rim} (x y : I.X) := |x.val-y.val|/(1-x.val*y.val)

theorem inside {I : Rim} (x y : I.X) : Box (distR x y) := by
  have j {u v : I.X} (h : u ≤ v) : Box (radius u.val v.val) :=
    let t := radius_range (box u).1 (show u.val ≤ v.val from h) (box v).2
    ⟨t.1,t.2.trans (box v).2⟩
  unfold distR
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from h))]
    exact j h
  rw [abs_of_nonneg (sub_nonneg.mpr (show y.val ≤ x.val from h)),mul_comm x.val]
  exact j h

theorem to_costD {I : Rim} (x y : I.X) (n : ℕ) : I.K n (x,y) = costD n (distR x y) :=
  disk_cut n (sep (box x).1 (box x).2 (box y).1 (box y).2)

#print axioms split_cap
end
end Passive.Ellipse.Rim
