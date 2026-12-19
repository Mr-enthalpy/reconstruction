import Passive.SweepJump
import Passive.SweepExterior

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc
variable {u x t : ℝ}

theorem inner_dist (ht : 0 ≤ t) (hi : t ≤ 1/4) (hu : u ≤ 1) (y : ℝ) :
    distSq t (point (-1) u y) * (1-radial u t)^2 =
      distSq t u * distSq (radial u t) (cos y) := by
  let s := √(distSq t u)
  have p : 0 < s := sqrt_pos.mpr (dist_pos ht hi hu)
  have e : s^2 = distSq t u := sq_sqrt (dist_pos ht hi hu).le
  change distSq t (point (-1) u y) * (1-(1+t-s)/(1+t+s))^2 =
    distSq t u * (1-2*((1+t-s)/(1+t+s))*cos y+((1+t-s)/(1+t+s))^2)
  field_simp
  unfold point distSq at *
  linear_combination (4*((1-2*t*((-1+u)/2+(u- -1)/2*cos y)+t^2)) -
    2*(1-2*t*u+t^2)*(1+cos y))*e

theorem inner_log (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (hu : u ≤ 1) (y : ℝ) :
    log (distSq t (point (-1) u y)) + 2*log (1-radial u t) =
      log (distSq t u) + log ‖den (radial u t) y‖ := by
  obtain ⟨a,b⟩ := radial_bound ht hi l.le hu
  have p : 0 < distSq (radial u t) (cos y) := by
    unfold distSq
    nlinarith [cos_le_one y,sq_pos_of_ne_zero (sub_ne_zero.mpr b.ne)]
  rw [show den (radial u t) y = ((distSq (radial u t) (cos y):ℝ):ℂ) by
      unfold distSq den; push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have e := congrArg log (inner_dist ht hi hu y)
  rw [log_mul (dist_pos ht hi (pt l.le hu y)).ne' (pow_ne_zero _ (sub_pos.mpr b).ne'),
    log_pow,log_mul (dist_pos ht hi hu).ne' p.ne'] at e
  norm_num at e
  exact e

def projectedLog (u t x : ℝ) :=
  ∫ y, (weight u t - series (radial u t) y.val)*testLog x (point (-1) u y.val) ∂angles

theorem inner_field (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (hu : u ≤ 1) (y : ℝ) :
    log (distSq t (point (-1) u y)) + projectedLog u t (point (-1) u y) = base u t := by
  obtain ⟨a,b⟩ := radial_bound ht hi l.le hu
  have hr := real_norm a b
  have m : (∫ z, lineLog (-1) u y z ∂angles) = log ((u+1)/4) := by
    simpa [series,den,sub_neg_eq_add] using line_integral l (r := 0) (by simp) y
  have c : Continuous (fun z : Phase => series (radial u t) z.val) :=
    (series_cont hr).comp continuous_subtype_val
  have i := line_int l y
  change _ + (∫ z, (weight u t - series (radial u t) z.val)*lineLog (-1) u y z ∂angles) = _
  simp_rw [sub_mul]
  rw [integral_sub (i.const_mul _) (product_int c i),integral_const_mul,m,
    line_integral l hr,sub_neg_eq_add,base]
  linarith [inner_log ht hi l hu y]

#print axioms inner_field
end
end Passive.Sweep
