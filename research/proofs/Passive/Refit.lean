import Passive.PhaseDistance

/-! The direct band may be re-fitted, and the admissible side intensity
can be any set. The test uses four direct and two mixed samples. -/
namespace Passive.Aperture
noncomputable section
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h e v : ℝ}
  {Θ : Type} {P : States Θ} {θ : Θ}

def tilt (μ : Measure ℝ) (P : States Θ) (θ : Θ) :=
  P.η θ/(1+P.η θ)-mean μ*(P.q θ/(1+P.η θ))

def cost (μ : Measure ℝ) (P : States Θ) (θ : Θ) (v : ℝ) :=
  |P.q θ/(1+P.η θ)| * second μ + |tilt μ P θ - v|

def FitsSix (Y I F : ℤ → ℝ) (v e : ℝ) :=
  (∀ j ∈ ({-1,0,1,2} : Finset ℤ), |Y j-F j| ≤ e) ∧
  (∀ j ∈ ({0,1} : Finset ℤ), |I j-blend F v j| ≤ e)

omit [IsProbabilityMeasure μ] in
theorem slide (Y : ℤ → ℝ) (u v : ℝ) (j : ℤ) :
    blend Y u j - blend Y v j = (u-v)*(Y (j+1)-Y (j-1)) := by
  unfold blend
  ring

theorem refit_lower (p : Supported μ h) (hh : h ≤ 1/8)
    (he : 0 ≤ P.η θ) (hv : v ∈ Set.Icc (0:ℝ) 1) {F : ℤ → ℝ}
    (fit : FitsSix (power μ) (image μ P θ) F v e) :
    cost μ P θ v ≤ 604*e := by
  have rebound (j : ℤ) (hj : j ∈ ({0,1} : Finset ℤ)) :
      |image μ P θ j-blend (power μ) v j| ≤ 2*e := by
    have q₁ := fit.1 (j-1) (by simp at hj ⊢;omega)
    have q₂ := fit.1 (j+1) (by simp at hj ⊢;omega)
    obtain ⟨a,b⟩ := abs_le.mp q₁
    obtain ⟨c,d⟩ := abs_le.mp q₂
    have av := sub_nonneg.mpr hv.2
    have l := mul_le_mul_of_nonneg_left a av
    have r := mul_le_mul_of_nonneg_left b av
    have z := mul_le_mul_of_nonneg_left c hv.1
    have w := mul_le_mul_of_nonneg_left d hv.1
    obtain ⟨u,t⟩ := abs_le.mp (fit.2 j hj)
    unfold blend at u t ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have en := (abs_nonneg _).trans (fit.2 1 (by simp))
  have q := phase_lower P θ he p hh v (add_nonneg en en |>.trans_eq (two_mul e).symm) rebound
  have u : |image μ P θ 1-blend (power μ) (tilt μ P θ) 1| ≤
      7*(|P.q θ/(1+P.η θ)| * second μ) := phase_upper P θ he p hh 1
  have a := abs_sub (image μ P θ 1-blend (power μ) v 1)
    (image μ P θ 1-blend (power μ) (tilt μ P θ) 1)
  rw [sub_sub_sub_cancel_left,slide,abs_mul] at a
  have b := mul_le_mul_of_nonneg_left (neighbor_bounds p hh).1
    (abs_nonneg (tilt μ P θ-v))
  unfold delta at b
  have l := b.trans (a.trans (add_le_add (rebound 1 (by simp)) u))
  have k := l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 7)))
  unfold cost
  exact (add_le_add q (show |tilt μ P θ-v| ≤ 564*e by linarith only [k])).trans
    (by linarith only)

theorem refit_upper (p : Supported μ h) (hh : h ≤ 1/8)
    (he : 0 ≤ P.η θ) (v : ℝ) (j : ℤ) :
    |image μ P θ j-blend (power μ) v j| ≤ 7*cost μ P θ v := by
  have b (m : ℤ) : 0 ≤ power μ m := integral_nonneg fun _ => sq_nonneg _
  have unit : |power μ (j+1)-power μ (j-1)| ≤ 1 := abs_le.mpr
    ⟨by linarith [b (j+1),power_le (μ := μ) (j-1)],
     by linarith [b (j-1),power_le (μ := μ) (j+1)]⟩
  have a := abs_add_le (image μ P θ j-blend (power μ) (tilt μ P θ) j)
    (blend (power μ) (tilt μ P θ) j-blend (power μ) v j)
  rw [sub_add_sub_cancel,slide,abs_mul] at a
  have u : |image μ P θ j-blend (power μ) (tilt μ P θ) j| ≤
      7*(|P.q θ/(1+P.η θ)| * second μ) := phase_upper P θ he p hh j
  unfold cost
  linarith [mul_le_of_le_one_right (abs_nonneg (tilt μ P θ-v)) unit,
    abs_nonneg (tilt μ P θ-v)]

#print axioms refit_lower
#print axioms refit_upper
end
end Passive.Aperture
