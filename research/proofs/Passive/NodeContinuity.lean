import Passive.NodeShift

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Filter
variable {C h L u : ℝ} {z w : ℂ} {k m : ℕ} {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def step (L h : ℝ) := radius L * (exp (2*h)-1)

theorem move (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℂ)
    (hh : 0 ≤ h) (l : u ≤ L) (d : ‖z-w‖ ≤ step L h) :
    masses μ g z u ≤ masses μ g w (u-h) := by
  have e : radius L ≤ radius u :=
    (log_le_log_iff (rpos _) (rpos _)).mp (by rw [rlog,rlog]; linarith)
  have p : 0 ≤ exp (2*h)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith))
  have r : radius (u-h) = radius u*exp (2*h) := by
    rw [radius,radius,show -2*(u-h) = -2*u+2*h by ring,exp_add,mul_assoc]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx
  change ‖w-g x‖ ≤ _
  have f : ‖z-g x‖ ≤ radius u := hx
  have a := norm_sub_le_norm_sub_add_norm_sub w z (g x)
  rw [norm_sub_rev w z] at a
  rw [r]
  unfold step at d
  linarith [mul_le_mul_of_nonneg_right e p]

theorem change_bound (s : Small k m μ ν C) (hc : 0 ≤ C)
    (box : ∀ᵐ x ∂μ, ‖axis x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hh : 0 ≤ h) (hl : h ≤ L) (d : ‖z-w‖ ≤ step L h) :
    actual k m μ ν w - actual k m μ ν z ≤ 2*(C*√2)*(h+exp (-L)) := by
  have e := shift_integral (s.profile z hz) (s.profile w hw) (by positivity) hh hl
    (fun u hu => add_le_add (mul_le_mul_of_nonneg_left (move μ axis hh hu.2 d) (by positivity))
      (mul_le_mul_of_nonneg_left (move ν chart hh hu.2 d) (by positivity)))
  rw [← actual_eq s box w hw,← actual_eq s box z hz,P,P,reference,reference]
  linarith

theorem actual_continuous (s : Small k m μ ν C) (hc : 0 ≤ C)
    (box : ∀ᵐ x ∂μ, ‖axis x‖ ≤ 1) :
    ContinuousOn (actual k m μ ν) {z | ‖z‖ ≤ 1} := by
  apply Metric.continuousOn_iff.mpr
  intro z hz ε he
  have q := tendsto_exp_neg_atTop_nhds_zero.const_mul (4*(C*√2))
  rw [mul_zero] at q
  obtain ⟨L,l,e⟩ := ((eventually_ge_atTop (1:ℝ)).and (q.eventually (gt_mem_nhds he))).exists
  have p := exp_pos (-L)
  have r : exp (-L) ≤ L := (exp_le_one_iff.mpr (by linarith : -L ≤ 0)).trans l
  refine ⟨step L (exp (-L)),mul_pos (rpos _) (sub_pos.mpr
    (one_lt_exp_iff.mpr (by positivity))),?_⟩
  intro w hw d
  rw [dist_eq_norm] at d
  have a := change_bound s hc box hw hz p.le r d.le
  rw [norm_sub_rev] at d
  have b := change_bound s hc box hz hw p.le r d.le
  rw [Real.dist_eq,abs_lt]
  change 4*(C*√2)*exp (-L) < ε at e
  constructor <;> linarith

#print axioms change_bound
#print axioms actual_continuous
end
end Passive.Nodes
