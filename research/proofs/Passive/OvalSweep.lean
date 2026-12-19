import Passive.OvalPoint

namespace Passive.Ellipse
noncomputable section
open MeasureTheory Filter Topology Charge
open Real (exp log)
variable {s e : ℝ}

def pointCap (e : ℝ) (ν : Measure Angle) (x : Angle) (n : ℕ) :=
  ∫ y, cap n (Oval.outer e x) (Oval.outer e y) ∂ν

theorem cap_cont (e : ℝ) (x : Angle) (n : ℕ) :
    Continuous (fun y => cap n (Oval.outer e x) (Oval.outer e y)) := by
  unfold cap
  exact (Continuous.log (by fun_prop) (fun _ =>
    ne_of_gt ((Real.exp_pos _).trans_le (le_max_left ..)))).neg

theorem point_le (a : Range e s) (x : Angle) (n : ℕ) :
    pointCap e (source a).law x n ≤ cross e s x := by
  have h : Tendsto (fun r : ℝ => 4*(1-r)/exp (-(n:ℝ))) (𝓝[<] 1) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => 4*(1-r)/exp (-(n:ℝ))) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (c.tendsto 1)
  have g := (abel_limit a x).add h
  rw [add_zero] at g
  apply ge_of_tendsto g
  filter_upwards [near_unit] with r p
  have j : Continuous (wall e r x) :=
    (wall_cont a.lo a.unit p.1.le p.2).comp (f := fun y : Angle => (x,y)) (continuous_const.prodMk continuous_id)
  exact avg_le (source a).law (cap_cont e x n) j (wall_lower a.lo a.unit p.1.le p.2 n x)

theorem equation26 (a : Range e s) (x : Angle) :
    Tendsto (pointCap e (source a).law x) atTop (𝓝 (cross e s x)) := by
  let b := pointCap e (source a).law x
  have m : Monotone b := by
    intro i j h
    exact integral_mono (μ := (source a).law) (integ (cap_cont e x i)) (integ (cap_cont e x j))
      (fun y => cap_mono _ _ h)
  have u : BddAbove (Set.range b) := ⟨cross e s x,Set.forall_mem_range.mpr (point_le a x)⟩
  have k : (⨆ n, b n) = cross e s x := by
    apply le_antisymm (ciSup_le (point_le a x))
    have t : Tendsto (fun r : ℝ => 2*log r) (𝓝[<] 1) (𝓝 0) := by
      have c : ContinuousAt (fun r : ℝ => 2*log r) 1 := by fun_prop (disch := norm_num)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) c.tendsto
    have g := (abel_limit a x).add t
    rw [add_zero] at g
    apply le_of_tendsto g
    filter_upwards [near_unit] with r p
    have v := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    obtain ⟨n,hn⟩ := (v.eventually_lt_const (pow_pos (sub_pos.mpr p.2) 2)).exists
    have j : Continuous (wall e r x) :=
      (wall_cont a.lo a.unit p.1.le p.2).comp (f := fun y : Angle => (x,y)) (continuous_const.prodMk continuous_id)
    have d : pointAbel e r (source a).law x ≤ b n + -(2*log r) :=
      avg_le (source a).law j (cap_cont e x n) (wall_upper a.lo a.unit p.1 p.2 hn.le x)
    exact le_trans (by linarith : pointAbel e r (source a).law x + 2*log r ≤ b n) (le_ciSup u n)
  rw [← k]
  exact tendsto_atTop_ciSup m u

#print axioms point_le
#print axioms equation26
end
end Passive.Ellipse
