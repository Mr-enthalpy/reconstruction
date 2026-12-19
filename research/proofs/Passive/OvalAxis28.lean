import Passive.OvalMean28

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Rim Flow Threshold MeasureTheory Filter Topology
variable (F : Family)

def axisR (e : ℝ) := radius (image e F.l F.a) (image e F.l F.b)
def denomR (e : ℝ) := (1-F.a*F.b)*(1-image e F.l F.a*image e F.l F.b)

theorem axis_change {e : ℝ} (p : e ∈ Icc (0:ℝ) (1/64)) :
    change e F.l F.a F.b / F.denomR e = F.axisR e-F.initial.R := by
  have a : 0 < 1-F.a*F.b := sep F.lo (by linarith [F.ab,F.hi]) (F.lo.trans F.ab.le)
    (by linarith [F.hi])
  have b : 0 < 1-image e F.l F.a*image e F.l F.b :=
    sep (F.moved p).lo ((F.moved p).ab.le.trans (F.moved p).hi)
      ((F.moved p).lo.trans (F.moved p).ab.le) (F.moved p).hi
  change _ = _ - radius F.a F.b
  rw [axisR,radius,radius,div_sub_div _ _ b.ne' a.ne',change,denomR,
    mul_comm (F.b-F.a) (1-image e _ _ * _),mul_comm (1-F.a*F.b) (1-image e _ _ * _)]

theorem denom_limit : Tendsto F.denomR (𝓝[>] 0) (𝓝 ((1-F.a*F.b)^2)) := by
  have c : Continuous F.denomR := by unfold denomR image move flux; fun_prop
  have k := c.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  simpa [ContinuousWithinAt,denomR,image,move,flux,pow_two] using k

theorem denom_positive : 0 < (1-F.a*F.b)^2 :=
  pow_pos (sep F.lo (by linarith [F.ab,F.hi]) (F.lo.trans F.ab.le)
    (by linarith [F.hi])) _

theorem axis_limit :
    Tendsto (fun e => (F.axisR e-F.initial.R)/e) (𝓝[>] 0) (𝓝 (F.f/(1-F.a*F.b)^2)) := by
  have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun e => change e F.l F.a F.b/e) (𝓝[>] 0) (𝓝 F.f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun e => 2209*e) (𝓝[>] 0) (𝓝 0) by simpa using id0.const_mul 2209)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
    have t : 0 < e := he
    rw [norm_eq_abs,div_sub' t.ne',abs_div,abs_of_pos t,div_le_iff₀ t]
    linarith [F.linear_error ⟨t.le,le_of_lt hu⟩]
  apply (lim.div F.denom_limit F.denom_positive.ne').congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
  rw [← F.axis_change ⟨le_of_lt he,le_of_lt hu⟩,div_right_comm]
  rfl

theorem axis_second (c : F.l = critical F.a F.b) :
    Tendsto (fun e => (F.axisR e-F.initial.R)/e^2) (𝓝[>] 0) (𝓝 (F.g/(1-F.a*F.b)^2)) := by
  have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun e => change e F.l F.a F.b/e^2) (𝓝[>] 0) (𝓝 F.g) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun e => 2209*e) (𝓝[>] 0) (𝓝 0) by simpa using id0.const_mul 2209)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
    have t : 0 < e := he
    obtain ⟨d,r,j⟩ := change_exp F.lo F.ab F.hi t.le (le_of_lt hu) F.p F.q
    change change e F.l F.a F.b = 0+e*F.f+e^2*F.g+e^3*d at r
    rw [(F.at_threshold c).1,mul_zero,zero_add,zero_add] at r
    have v : |d| ≤ 2209 := by
      linarith [abs_nonneg (firstChange F.l F.a F.b),abs_nonneg (secondChange F.l F.a F.b),
        abs_nonneg (0:ℝ)]
    rw [norm_eq_abs,div_sub' (pow_pos t 2).ne',r,add_sub_cancel_left,
      abs_div,abs_mul,abs_of_pos (pow_pos t 2),abs_of_pos (pow_pos t 3),
      div_le_iff₀ (pow_pos t 2)]
    linarith [mul_le_mul_of_nonneg_left v (pow_pos t 3).le]
  apply (lim.div F.denom_limit F.denom_positive.ne').congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with e he hu
  rw [← F.axis_change ⟨le_of_lt he,le_of_lt hu⟩,div_right_comm]
  rfl

#print axioms axis_second
#print axioms axis_limit
end
end Passive.Ellipse.Family
