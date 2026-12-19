import Passive.OvalAbel
import Passive.OvalWallMean

namespace Passive.Ellipse
noncomputable section
open Filter Topology Charge MeasureTheory
open Real (exp log)
variable {e B : ℝ}

theorem avg_le {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ} (a : Continuous f) (b : Continuous g)
    {d : ℝ} (h : ∀ x, f x ≤ g x + d) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + d := by
  have m := integral_mono (μ := μ) (integ a) ((integ b).add (integrable_const d)) h
  simp only [Pi.add_apply] at m
  rw [integral_add (integ b) (integrable_const _)] at m
  simpa using m

def exterior (e : ℝ) (ν : Measure Angle) (n : ℕ) :=
  ∫ z, kernel (Oval.outer e) (Oval.outer e) n z ∂ν.prod ν

theorem near_unit : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r ∧ r < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin

variable (ν : Measure Angle) [IsProbabilityMeasure ν]

theorem cap_partial (l : 0 ≤ e) (u : e ≤ 1)
    (h : ∀ n, exterior e ν n ≤ B) (s : Finset ℕ) :
    (∑ j ∈ s, modeCost e ν j) ≤ B := by
  have m : Tendsto (fun r : ℝ => ∑ j ∈ s, r^j*modeCost e ν j) (𝓝[<] 1)
      (𝓝 (∑ j ∈ s, modeCost e ν j)) := by
    have c : Continuous (fun r : ℝ => ∑ j ∈ s, r^j*modeCost e ν j) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (c.tendsto 1)
  have b : Tendsto (fun r : ℝ => B+ -(2*log r)) (𝓝[<] 1) (𝓝 B) := by
    have c : ContinuousAt (fun r : ℝ => B+ -(2*log r)) 1 := by fun_prop (disch := norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) c.tendsto
  apply le_of_tendsto_of_tendsto m b
  filter_upwards [near_unit] with r hr
  obtain ⟨p,q⟩ := hr
  have a := smooth_sum ν l u p.le q
  have d := a.summable.sum_le_tsum s (fun i _ => mul_nonneg (pow_nonneg p.le i)
    (mode_nonneg l u ν i))
  rw [a.tsum_eq] at d
  have k := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := (k.eventually_lt_const (pow_pos (sub_pos.mpr q) 2)).exists
  have j : smoothCost e r ν ≤ exterior e ν n + -(2*log r) :=
    avg_le (ν.prod ν) (wall_cont l u p.le q)
      (kernel (Oval.outer e) (Oval.outer e) n).continuous
      (fun z => wall_upper l u p q hn.le z.1 z.2)
  exact d.trans (j.trans (add_le_add (h n) le_rfl))

theorem cap_series (l : 0 ≤ e) (u : e ≤ 1) :
    (∀ n, exterior e ν n ≤ B) ↔ ∃ W ≤ B, HasSum (modeCost e ν) W := by
  constructor
  · intro h
    have a := cap_partial ν l u h
    have b := summable_of_sum_le (f := modeCost e ν) (fun j => mode_nonneg l u ν j) a
    exact ⟨_,b.tsum_le_of_sum_le a,b.hasSum⟩
  rintro ⟨W,k,a⟩ n
  have lim : Tendsto (fun r : ℝ => W+4*(1-r)/exp (-(n:ℝ))) (𝓝[<] 1) (𝓝 W) := by
    have c : Continuous (fun r : ℝ => W+4*(1-r)/exp (-(n:ℝ))) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (c.tendsto 1)
  apply le_trans _ k
  apply ge_of_tendsto lim
  filter_upwards [near_unit] with r hr
  obtain ⟨p,q⟩ := hr
  have g : smoothCost e r ν ≤ W := hasSum_le
    (fun j => mul_le_of_le_one_left (mode_nonneg l u ν j) (pow_le_one₀ p.le q.le))
    (smooth_sum ν l u p.le q) a
  have j : exterior e ν n ≤ smoothCost e r ν + 4*(1-r)/exp (-(n:ℝ)) :=
    avg_le (ν.prod ν) (kernel (Oval.outer e) (Oval.outer e) n).continuous
      (wall_cont l u p.le q) (fun z => wall_lower l u p.le q n z.1 z.2)
  exact j.trans (add_le_add g le_rfl)

#print axioms cap_partial
#print axioms cap_series
end
end Passive.Ellipse
