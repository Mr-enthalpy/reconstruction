import Passive.OvalQuadratic
import Passive.OvalPenalty

namespace Passive.Ellipse.Family
noncomputable section
open Real Set MeasureTheory Filter Topology
variable (F : Family) {k d : ℕ → ℕ}

def loss28 (μ : Measure F.initial.X) := F.G/F.K*F.meanB μ

theorem loss_pos (μ : Measure F.initial.X) [IsProbabilityMeasure μ] : 0 < F.loss28 μ :=
  mul_pos (div_pos F.drift F.gain) (zero_lt_one.trans_le (F.split μ).2)

theorem noise_response {μ : Measure F.initial.X} [IsProbabilityMeasure μ] (h : F.optimal μ)
    (c : F.l = F.star) (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k)
    {γ : ℝ → ℝ} {ε : ℝ → ℕ → ℝ} {τ : ℝ}
    (a : ∀ᶠ e in 𝓝[>] (0:ℝ), (∀ i, 0 < ε e i) ∧ 0 ≤ γ e ∧
      Tendsto (fun i => -log (ε e i)/(k i:ℝ)) atTop (𝓝 (γ e)))
    (b : Tendsto (fun e => (F.value 0-γ e)/e^2) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (fun e =>
      (limUnder atTop fun i => F.penalty e (d i) (k i) (ε e i))/e^2)
      (𝓝[>] 0) (𝓝 (min (F.loss28 μ) (max 0 (F.loss28 μ-τ)))) := by
  have u : Tendsto (fun e => (F.value 0-F.value e)/e^2) (𝓝[>] 0) (𝓝 (F.loss28 μ)) := by
    have l := (F.quadratic h c).neg
    rw [neg_mul,neg_neg] at l
    refine l.congr' (Eventually.of_forall fun e => ?_)
    simp only [← neg_div,neg_sub]
  apply (u.min (tendsto_const_nhds.max (u.sub b))).congr'
  filter_upwards [a,F.eventually_small] with e w p
  have s : 12000*e ≤ F.g := by rw [g,c]; exact p.2.2.2
  have r := F.critical_penalty ⟨p.1.le,p.2.1⟩ c s hk hp hd j
  have l := r.2.2.2 (ε e) w.1 (γ e) w.2.1 w.2.2
  rw [l.limUnder_eq,← min_div_div_right (sq_nonneg e),← max_div_div_right (sq_nonneg e),
    zero_div,← sub_div,sub_sub_sub_cancel_left]

#print axioms loss_pos
#print axioms noise_response
end
end Passive.Ellipse.Family
