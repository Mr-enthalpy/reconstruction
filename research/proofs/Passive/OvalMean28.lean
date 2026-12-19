import Passive.OvalEquation28

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow Threshold MeasureTheory Filter Topology
variable (F : Family)

def atGain (l : ℝ) (h : Gain l) : Family := { F with l := l, p := h.1, q := h.2 }
def pivotGain := F.atGain (critical F.a F.b)
  ⟨(Threshold.range F.lo F.ab F.hi).1.le,(Threshold.range F.lo F.ab F.hi).2.le⟩

theorem zero_variation {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ)
    (c : F.l = critical F.a F.b) : F.average μ = 0 := by
  have f := F.equation28 h
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at f
  apply tendsto_nhds_unique f
  have m : Tendsto (fun e : ℝ => 18000/(F.b-F.a)*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (18000/(F.b-F.a))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ m
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
  have t : 0 < e := he
  have k := F.orders ⟨t.le,le_of_lt hu⟩
  rw [(F.at_threshold c).1,abs_zero,mul_zero,zero_add] at k
  rw [sub_zero,norm_eq_abs,slope_def_field,sub_zero,abs_div,abs_of_pos t,
    div_le_iff₀ t,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.ab)]
  linarith

def meanA (μ : Measure F.initial.X) := ∫ z, A z.1.val z.2.val ∂μ.prod μ
def meanB (μ : Measure F.initial.X) := ∫ z, B z.1.val z.2.val ∂μ.prod μ

theorem split (μ : Measure F.initial.X) [IsProbabilityMeasure μ] :
    F.average μ = F.meanA μ - F.l*F.meanB μ ∧ 1 ≤ F.meanB μ := by
  have w (z : F.initial.X × F.initial.X) : 1-z.1.val*z.2.val ≠ 0 :=
    (sep (box z.1).1 (box z.1).2 (box z.2).1 (box z.2).2).ne'
  have i : Integrable (fun z => A z.1.val z.2.val) (μ.prod μ) :=
    Continuous.integrable_of_hasCompactSupport (by unfold A; fun_prop (disch := exact w))
      (.of_compactSpace _)
  have j : Integrable (fun z => B z.1.val z.2.val) (μ.prod μ) :=
    Continuous.integrable_of_hasCompactSupport (by unfold B; fun_prop (disch := exact w))
      (.of_compactSpace _)
  constructor
  · unfold average score meanA meanB
    rw [integral_sub i (j.const_mul _),integral_const_mul]
  have k := integral_mono (integrable_const (1:ℝ)) j (fun z => by
    rw [B,le_div_iff₀ (sep (box z.1).1 (box z.1).2 (box z.2).1 (box z.2).2)]
    linarith [mul_nonneg (box z.1).1 (box z.2).1])
  simpa [meanB,measureReal_def] using k

theorem mean_identity {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ) :
    F.meanA μ / F.meanB μ = critical F.a F.b ∧
      F.average μ = (critical F.a F.b-F.l)*F.meanB μ := by
  have k : F.meanA μ - critical F.a F.b * F.meanB μ = 0 :=
    (F.pivotGain.split μ).1.symm.trans (F.pivotGain.zero_variation h rfl)
  obtain ⟨s,u⟩ := F.split μ
  rw [div_eq_iff (by linarith : F.meanB μ ≠ 0)]
  constructor <;> linarith

#print axioms zero_variation
#print axioms mean_identity
end
end Passive.Ellipse.Family
