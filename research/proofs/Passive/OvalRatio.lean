import Passive.OvalScore
import Passive.OvalFactor

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
variable {e l x y : ℝ}

def den (e l x y : ℝ) := (1+x*(e*first l x))*(1+y*(e*first l y))

theorem den_pos (p : Small e) (g : Gain l) (a : Site x) (b : Site y) :
    0 < den e l x y :=
  mul_pos (by linarith [denom p g a]) (by linarith [denom p g b])

theorem identities (p : Small e) (g : Gain l) (a : Site x) (b : Site y) :
    step e l y - step e l x = (y-x)*factor e l x y (H l x y)/den e l x y ∧
    1-step e l x*step e l y = (1-x*y)*factor e l x y (J l x y)/den e l x y := by
  have u : 0 < 1+x*(e*first l x) := by linarith [denom p g a]
  have v : 0 < 1+y*(e*first l y) := by linarith [denom p g b]
  have w : 0 < 1-x*y := by nlinarith [a.1,a.2,b.1,b.2]
  have d := (coeff a b l).1
  unfold step den factor H J
  constructor
  · rw [div_sub_div _ _ v.ne' u.ne',mul_comm (1+y*_) (1+x*_)]
    congr 1
    linear_combination (e*(1-x*y)) * d
  rw [div_mul_div_comm,one_sub_div (mul_pos u v).ne']
  congr 1
  rw [mul_sub (1-x*y),mul_add (1-x*y),mul_left_comm (1-x*y) e,
    mul_div_cancel₀ _ w.ne']
  linear_combination (e*(y-x)) * d

theorem strict (p : Small e) (g : Gain l) (a : Site x) (b : Site y) (h : x < y) :
    step e l x < step e l y := by
  apply sub_pos.mp
  rw [(identities p g a b).1]
  exact div_pos (mul_pos (sub_pos.mpr h)
    (by linarith [(log_factor p g a b (bounds g a b).1).1])) (den_pos p g a b)

#print axioms identities
#print axioms strict
end
end Passive.Ellipse.Flow
