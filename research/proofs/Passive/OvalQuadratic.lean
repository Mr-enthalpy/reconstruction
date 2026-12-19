import Passive.OvalDifference
import Passive.OvalDrift

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow Threshold MeasureTheory Filter Topology
variable (F : Family)

theorem quadratic {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ)
    (c : F.l = F.star) :
    Tendsto (fun e => (F.value e-F.value 0)/e^2) (𝓝[>] 0)
      (𝓝 (-(F.G/F.K)*F.meanB μ)) := by
  have m := (F.difference_limit c).add (F.value_match h c)
  have d : F.fullGain.f = F.K*(1-F.star) := rfl
  have j : F.fullGain.average μ = (F.star-1)*F.meanB μ :=
    (F.fullGain.mean_identity h).2
  have k : F.g = F.G := by rw [g,c]; rfl
  have v : 0 < 1-F.star := sub_pos.mpr F.star_range.2
  have u := F.gain
  have eq : F.fullGain.average μ * F.scale28 = -(F.G/F.K)*F.meanB μ := by
    rw [j,scale28,d,k,show F.star-1 = -(1-F.star) by ring]
    field_simp
  rw [zero_add,eq] at m
  apply m.congr'
  filter_upwards with e
  simp only [← add_div,sub_add_sub_cancel]

theorem root_speed {r : ℝ → ℝ} (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), F.Root e (r e)) :
    Tendsto (fun e => (r e-F.star)/e) (𝓝[>] 0) (𝓝 (-(F.G/F.K))) := by
  have m : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun e => 8159/F.K*e) (𝓝[>] 0) (𝓝 0) by
      simpa using m.const_mul (8159/F.K))
  filter_upwards [hr,F.eventually_small] with e a b
  have t := b.1
  rw [norm_eq_abs,div_sub' t.ne',abs_div,abs_of_pos t,div_le_iff₀ t,
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ F.gain,
    ← abs_of_pos F.gain,← abs_mul,abs_of_pos F.gain]
  rw [show (r e-F.star-e * -(F.G/F.K))*F.K = -(F.K*(F.star-r e)-e*F.G) by
    rw [sub_mul,mul_assoc,neg_mul,div_mul_cancel₀ _ F.gain.ne']; ring,abs_neg]
  linarith [F.shift b a]

theorem root_response {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ)
    (c : F.l = F.star) {r : ℝ → ℝ} (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), F.Root e (r e)) :
    Tendsto (fun e => (F.value e-F.value 0)/(e*(r e-F.star))) (𝓝[>] 0) (𝓝 (F.meanB μ)) := by
  have t := neg_ne_zero.mpr (div_pos F.drift F.gain).ne'
  have k := (F.quadratic h c).div (F.root_speed hr) t
  rw [mul_div_cancel_left₀ _ t] at k
  refine k.congr' ?_
  filter_upwards [hr,F.eventually_small] with e a b
  have p := b.1
  have q := sub_ne_zero.mpr (F.root_location b a).2.ne
  simp only [Pi.div_apply]
  field_simp

theorem response_exists (c : F.l = F.star) :
    ∃ (μ : Measure F.initial.X) (r : ℝ → ℝ), IsProbabilityMeasure μ ∧ F.optimal μ ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ), F.Root e (r e)) ∧
      Tendsto (fun e => (F.value e-F.value 0)/(e*(r e-F.star))) (𝓝[>] 0) (𝓝 (F.meanB μ)) := by
  classical
  obtain ⟨μ,i,h⟩ := F.initial.equilibrium
  let r := fun e => if p : F.Small e then (F.unique_root p).exists.choose else 0
  have t : ∀ᶠ e in 𝓝[>] (0:ℝ), F.Root e (r e) := by
    filter_upwards [F.eventually_small] with e p
    simpa only [r,dif_pos p] using (F.unique_root p).exists.choose_spec
  exact ⟨μ,r,i,h,t,F.root_response h c t⟩

#print axioms response_exists
#print axioms quadratic
#print axioms root_speed
#print axioms root_response
end
end Passive.Ellipse.Family
