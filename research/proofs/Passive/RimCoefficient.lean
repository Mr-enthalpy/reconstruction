import Passive.CayleyThird
import Passive.RimMinimum

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology Ellipse Ellipse.Rim
variable (E : Band)

theorem mass_coefficient :
    8*E.moment = E.diskRim.shapeFactor * E.ratio rightEnd := by
  have a := E.diskRim.third_identity E.equilibrium E.rim_upper E.minimize
  have b : E.diskRim.R ≤ 1/3 :=
    (radius_range E.lo E.ab.le E.diskRim.hi).2.trans E.rim_upper
  have d : E.diskRim.peak E.equilibrium = E.ratio rightEnd := by
    rw [E.ratio_end]
    exact E.diskRim.peak_formula b E.minimize
  rw [d] at a
  conv_rhs => rw [← a]
  congr 1
  rw [equilibrium,integral_map E.map_cont.measurable.aemeasurable
      E.diskRim.third_cont.aestronglyMeasurable,Profile.integral,moment]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  let t := E.t x
  change speed t 1 * E.p (rightEnd,x) = E.p (rightEnd,x)*(cayley t*(cayley t^2-1)/4)
  have p : 0 < 1-t := by unfold t; linarith [E.t_hi x]
  rw [speed,show distSq t 1=(1-t)^2 by unfold distSq; ring,sqrt_sq p.le,cayley]
  field_simp
  ring

theorem end_gt : 1 < E.ratio rightEnd :=
  E.start.symm.trans_lt (E.increasing (show left < rightEnd from (by norm_num : (-1:ℝ) < 1)))

theorem coefficient_limit {u : ℕ → Param} (a : Approach u) :
    Tendsto (fun i => (E.exponent (u i)-Long.limitValue E.a E.b) /
      (Long.onset E.a E.b-E.ratio (u i))^2) atTop
      (𝓝 (1/(cayley E.a ^ 2 + cayley E.b ^ 2 - 2))) := by
  have w := E.quadratic_limit a
  rw [E.mass_coefficient,E.endpoint_value,
    show E.ratio rightEnd / (E.diskRim.shapeFactor * E.ratio rightEnd) = 1/E.diskRim.shapeFactor by
      simpa only [one_mul] using mul_div_mul_right (1:ℝ) E.diskRim.shapeFactor
        (zero_lt_one.trans E.end_gt).ne',E.ratio_end] at w
  exact w

#print axioms mass_coefficient
#print axioms coefficient_limit
end
end Passive.Sweep.Band
