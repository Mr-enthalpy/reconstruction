import Passive.OvalAxis28

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow Threshold MeasureTheory Filter Topology
variable (F : Family)

def fullGain := F.atGain 1 ⟨zero_le_one,le_rfl⟩
def scale28 := F.g/F.fullGain.f

theorem full_pos : 0 < F.fullGain.f :=
  F.fullGain.leading.2.mpr (Threshold.range F.lo F.ab F.hi).2

theorem scale_pos (c : F.l = critical F.a F.b) : 0 < F.scale28 :=
  div_pos (F.at_threshold c).2 F.full_pos

theorem rescale {r : ℝ} (p : 0 < r) :
    Tendsto (fun e : ℝ => r*e^2) (𝓝[>] 0) (𝓝[>] 0) := by
  have m : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (m.pow 2).const_mul r,?_⟩
  filter_upwards [self_mem_nhdsWithin] with e h
  exact mul_pos p (pow_pos (show 0 < e from h) 2)

theorem rescale_quotient {r q a : ℝ} {f : ℝ → ℝ} (p : 0 < r)
    (h : Tendsto (fun e => (f e-a)/e) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun e => (f (r*e^2)-a)/e^2) (𝓝[>] 0) (𝓝 (q*r)) := by
  apply ((h.comp (rescale p)).mul_const r).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have m : 0 < e := he
  simp only [Function.comp_apply]
  field_simp

theorem axis_match (c : F.l = critical F.a F.b) :
    Tendsto (fun e => (F.axisR e-F.fullGain.axisR (F.scale28*e^2))/e^2) (𝓝[>] 0) (𝓝 0) := by
  have t := rescale_quotient (F.scale_pos c) F.fullGain.axis_limit
  have m := (F.axis_second c).sub t
  have j : F.g/(1-F.a*F.b)^2-F.fullGain.f/(1-F.fullGain.a*F.fullGain.b)^2*F.scale28 = 0 := by
    change F.g/(1-F.a*F.b)^2-F.fullGain.f/(1-F.a*F.b)^2*(F.g/F.fullGain.f) = 0
    have u := F.full_pos
    have v := F.denom_positive
    field_simp
    ring
  rw [j] at m
  refine m.congr' (Eventually.of_forall fun e => ?_)
  change (F.axisR e-F.initial.R)/e^2-(F.fullGain.axisR (F.scale28*e^2)-F.initial.R)/e^2 = _
  ring

theorem value_match {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ)
    (c : F.l = critical F.a F.b) :
    Tendsto (fun e => (F.fullGain.value (F.scale28*e^2)-F.value 0)/e^2) (𝓝[>] 0)
      (𝓝 (F.fullGain.average μ*F.scale28)) := by
  have t := F.fullGain.equation28 h
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at t
  apply rescale_quotient (F.scale_pos c)
  apply t.congr'
  filter_upwards with e
  rw [slope_def_field,sub_zero,F.fullGain.zero,F.zero]
  rfl

#print axioms axis_match
#print axioms value_match
end
end Passive.Ellipse.Family
