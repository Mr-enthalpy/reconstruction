import Passive.OvalRescale

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow Threshold MeasureTheory Filter Topology
variable (F : Family)

theorem difference {e t : ℝ} (a : e ∈ Icc (0:ℝ) (1/64)) (b : t ∈ Icc (0:ℝ) (1/64)) :
    |F.value e-F.fullGain.value t| ≤ 3649*e^3 + 3649*t^3 +
      4/(F.b-F.a)* |F.axisR e-F.fullGain.axisR t| := by
  have k := Rim.modulus (F.moved_span a) (F.fullGain.moved_span b)
  have l : |(F.moved a).V-(F.fullGain.moved b).V| ≤
      4/(F.b-F.a)* |F.axisR e-F.fullGain.axisR t| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.ab)]
    change |(F.moved a).V-(F.fullGain.moved b).V| * (F.b-F.a) ≤
      4* |(F.moved a).R-(F.fullGain.moved b).R|
    linarith
  have p := abs_le.mp (F.approximation a)
  have q := abs_le.mp (F.fullGain.approximation b)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2]

theorem difference_limit (c : F.l = critical F.a F.b) :
    Tendsto (fun e => (F.value e-F.fullGain.value (F.scale28*e^2))/e^2) (𝓝[>] 0) (𝓝 0) := by
  have m : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have j := ((m.const_mul 3649).add ((m.pow 4).const_mul (3649*F.scale28^3))).add
    ((F.axis_match c).abs.const_mul (4/(F.b-F.a)))
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero,abs_zero,add_zero] at j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ j
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0:ℝ) (1/64) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
    exact ⟨le_of_lt he,le_of_lt hu⟩
  filter_upwards [u,(rescale (F.scale_pos c)).eventually u,self_mem_nhdsWithin] with e a b he
  have t : 0 < e := he
  simp only [sub_zero,norm_eq_abs,abs_div,abs_of_pos (pow_pos t 2)]
  rw [div_le_iff₀ (pow_pos t 2),add_mul,mul_assoc (4/(F.b-F.a)),
    div_mul_cancel₀ _ (pow_pos t 2).ne']
  linarith [F.difference a b]

#print axioms difference_limit
end
end Passive.Ellipse.Family
