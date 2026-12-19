import Passive.MomentExpansion
import Passive.Moment

namespace Passive.Aperture
noncomputable section
open Real MeasureTheory Coherent
variable {h : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def oddSignal (μ : Measure ℝ) (m : ℤ) := (cross μ m-cross μ (-m))/2

theorem odd_pair (p : Supported μ h) (hr : 0 < second μ) :
    |oddSignal μ 1-((1/4-curvature)*skew μ+(1/4+curvature)*mean μ)| ≤ 35/2*h^2 ∧
    |oddSignal μ 2+8/9*(mean μ+skew μ)| ≤ 35/2*h^2 := by
  constructor
  · have a := abs_le.mp (remainder_bound p hr 1)
    have b := abs_le.mp (remainder_bound p hr (-1))
    norm_num [oddSignal,remainder,profile,reciprocal,skewSlope,meanSlope,oddTerm,evenTerm,
      pairWeight,weight] at a b ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have a := abs_le.mp (remainder_bound p hr 2)
    have b := abs_le.mp (remainder_bound p hr (-2))
    norm_num [oddSignal,remainder,profile,reciprocal,skewSlope,meanSlope,oddTerm,evenTerm,
      pairWeight,weight] at a b ⊢
    exact abs_le.mpr ⟨by linarith [sq_nonneg h],by linarith [sq_nonneg h]⟩

theorem readout (p : Supported μ h) (hr : 0 < second μ) {y₁ y₂ δ : ℝ}
    (lo : |y₁-oddSignal μ 1| ≤ δ) (hi : |y₂-oddSignal μ 2| ≤ δ) :
    |meanFromOdd curvature y₁ y₂-mean μ| ≤ 35*h^2+2*δ ∧
    |skewFromOdd curvature y₁ y₂-skew μ| ≤ 35*h^2+2*δ := by
  have hp := (abs_nonneg _).trans lo
  have a : 1 ≤ curvature := by unfold curvature; nlinarith [pi_gt_three]
  obtain ⟨j,k⟩ := odd_pair p hr
  rw [show 35*h^2+2*δ=2*(δ+35/2*h^2) by ring]
  apply odd_inverse a (by positivity)
  · exact (abs_sub_le _ (oddSignal μ 1) _).trans (add_le_add lo j)
  · rw [show y₂+8/9*(mean μ+skew μ)=
      y₂-oddSignal μ 2+(oddSignal μ 2+8/9*(mean μ+skew μ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hi k)

#print axioms readout
end
end Passive.Aperture
