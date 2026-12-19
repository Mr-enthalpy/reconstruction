import Passive.OvalEnvelope28
import Passive.OvalMatch28
import Passive.OvalRadius28
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow MeasureTheory Filter Topology
variable (F : Family) {e : ℝ}

theorem value_remainder (p : e ∈ Icc (0:ℝ) (1/64))
    {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ) :
    |F.value e - F.value 0 - e*F.average μ| ≤ (110+6144/(F.b-F.a))*e^2 := by
  have q : Flow.Small e := by rw [Flow.Small,abs_of_nonneg p.1]; exact p.2
  have v : (F.b-F.a)/8 ≤ (F.path q).R :=
    (spread q F.gainBox F.left F.right F.ab).trans (F.path q).span
  have w : (F.b-F.a)/8 ≤ (F.moved p).R := by linarith [F.moved_span p,F.ab]
  have r := (F.moved p).endpoint_modulus (F.path q)
  have d : |(F.moved p).R-(F.path q).R| ≤ 384*e^2 := by
    refine r.trans ?_
    change 4*(|image e F.l F.a-step e F.l F.a| + |image e F.l F.b-step e F.l F.b|) ≤ _
    linarith [Flow.close p F.gainBox F.left,Flow.close p F.gainBox F.right]
  have k : |(F.moved p).V-(F.path q).V| ≤ 6144/(F.b-F.a)*e^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.ab)]
    linarith [Rim.modulus w v]
  have i := abs_le.mp (F.approximation p)
  have j := abs_le.mp (F.squeeze28 q h)
  rw [F.zero,abs_le]
  constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2,
    mul_le_mul_of_nonneg_right p.2 (sq_nonneg e),sq_nonneg e]

theorem equation28 {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ) :
    HasDerivWithinAt F.value (F.average μ) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  let M := 110+6144/(F.b-F.a)
  have m : Tendsto (fun e : ℝ => M*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ m
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
  have t : 0 < e := he
  have b := F.value_remainder ⟨t.le,le_of_lt hu⟩ h
  rw [norm_eq_abs,slope_def_field,sub_zero,div_sub' t.ne',abs_div,abs_of_pos t,
    div_le_iff₀ t]
  unfold M
  linarith

#print axioms value_remainder
#print axioms equation28
end
end Passive.Ellipse.Family
