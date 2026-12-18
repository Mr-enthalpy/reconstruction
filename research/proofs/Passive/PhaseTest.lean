import Passive.Contrast

/-! A statistic of six calibrated numbers. No unmeasured coefficient in the test. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

def observed (Y I : ℤ → ℝ) :=
  (((Y 1-Y (-1))/(Y 1+Y (-1)))*((I 1-Y 0)/(Y 2-Y 0)) -
    (I 0-Y (-1))/(Y 1+Y (-1)))

def correction (μ : Measure ℝ) :=
  delta μ 0/sideSum μ*(interference μ 1/delta μ 1) - interference μ 0/sideSum μ

theorem corr_bound (p : Supported μ h) (hh : h ≤ 1/8) (pos : 0 < sideSum μ) :
    |correction μ-1| ≤ 10*h^2 := by
  have hp := (abs_nonneg _).trans (mean_le p)
  obtain ⟨a,b⟩ := center_bounds p
  obtain ⟨c,d⟩ := neighbor_bounds p hh
  have u : |delta μ 0/sideSum μ| ≤ 2*h := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos];exact a
  have v : |interference μ 1/delta μ 1| ≤ 4*h := by
    rw [abs_div,div_le_iff₀ (by linarith : 0 < |delta μ 1|)]
    linarith [mul_le_mul_of_nonneg_left c hp]
  have l := mul_le_mul u v (abs_nonneg _) (by positivity)
  rw [← abs_mul] at l
  have k : |interference μ 0/sideSum μ+1| ≤ 2*h^2 := by
    rw [div_add_one pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact b
  unfold correction
  exact abs_le.mpr ⟨by linarith [(abs_le.mp k).2,(abs_le.mp l).1],
    by linarith [(abs_le.mp k).1,(abs_le.mp l).2]⟩

omit [IsProbabilityMeasure μ] in
theorem linear_shape (P : States Θ) (θ : Θ) (j : ℤ) (he : 0 ≤ P.η θ) :
    image μ P θ j-power μ (j-1) = (P.η θ/(1+P.η θ))*delta μ j +
      (P.q θ/(1+P.η θ))*interference μ j := by
  have hn : 1+P.η θ ≠ 0 := by linarith
  unfold image delta
  field_simp
  ring

theorem statistic (P : States Θ) (θ : Θ) (he : 0 ≤ P.η θ) (p : Supported μ h)
    (hh : h ≤ 1/8) (pos : 0 < sideSum μ) :
    observed (power μ) (image μ P θ) = P.q θ/(1+P.η θ)*correction μ := by
  have b := (neighbor_bounds p hh).1
  have hn := abs_pos.mp (show 0 < |delta μ 1| by linarith)
  change delta μ 0 / sideSum μ * ((image μ P θ 1-power μ (1-1))/delta μ 1) -
    (image μ P θ 0-power μ (0-1))/sideSum μ = _
  rw [linear_shape P θ 1 he,linear_shape P θ 0 he,correction]
  have nz := pos.ne'
  have hp : 1+P.η θ ≠ 0 := by linarith
  field_simp
  ring

theorem phase_test (P : States Θ) (θ : Θ) (he : 0 ≤ P.η θ)
    (p : Supported μ h) (hh : h ≤ 1/8) (pos : 0 < sideSum μ) :
    let y := observed (power μ) (image μ P θ)
    let c := P.q θ/(1+P.η θ)
    |y-c| ≤ |c| * (10*h^2) ∧ (y = 0 ↔ P.q θ = 0) ∧ (0 < y ↔ 0 < P.q θ) := by
  have hp := (abs_nonneg _).trans (mean_le p)
  have e := corr_bound p hh pos
  have hpos : 0 < correction μ := by nlinarith [(abs_le.mp e).1]
  have den : 0 < 1+P.η θ := by linarith
  dsimp only
  rw [statistic P θ he p hh pos]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_sub_one,abs_mul]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _)
  · simp [mul_eq_zero,div_eq_zero_iff,den.ne',hpos.ne']
  · rw [mul_pos_iff_of_pos_right hpos,div_pos_iff_of_pos_right den]

#print axioms statistic
#print axioms phase_test
end
end Passive.Aperture
