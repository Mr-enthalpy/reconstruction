import Passive.NodeDensity

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Arc Set
variable {a b t : ℝ} {z w : ℂ} {μ ν : Measure ℝ} {ξ : Measure ℂ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {k m : ℕ} {branch : ℂ → ℂ}

def density (branch : ℂ → ℂ) (z : ℂ) (t : ℝ) := (branch z / (z-t)).re

/-- ξ is on the unreflected circle. chart has been reflected to match axis.
The square-root bound does not depend on which branch solves the equations. -/
structure Swept (a b : ℝ) (k m : ℕ) (μ ν : Measure ℝ) (ξ : Measure ℂ)
    (branch : ℂ → ℂ) : Prop where
  unit : ∀ᵐ z ∂ξ, ‖z‖ = 1
  root : ∀ᵐ z ∂ξ, (branch z)^2 = (z-a)*(z-b)
  swept : ∀ S : Set ℝ, MeasurableSet S → μ.real S =
    ∫ z, (∫ θ in point a b ⁻¹' S, density branch z (point a b θ) ∂law) ∂ξ
  complement : ∀ S : Set ℝ, MeasurableSet S →
    m*ν.real {x | (chart x).re ∈ S} + k*ξ.real {z | (-z.re) ∈ S} =
      ((k:ℝ)+m)*law.real (point (-1) 1 ⁻¹' S)

theorem density_bound (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hz : ‖z‖ = 1) (root : branch z ^ 2 = (z-a)*(z-b)) (ht : t ∈ Icc a b) :
    ‖density branch z t‖ ≤ 5/3 := by
  have far (s : ℝ) (hs : s ∈ Icc a b) : 3/4 ≤ ‖z-s‖ ∧ ‖z-s‖ ≤ 5/4 := by
    have n : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo.trans hs.1)]
    constructor
    · linarith [norm_sub_norm_le z (s:ℂ),hs.2]
    · linarith [norm_sub_le z (s:ℂ),hs.2]
  have r : ‖branch z‖ ≤ 5/4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),← norm_pow,root,norm_mul,pow_two]
    exact mul_le_mul (far a (left_mem_Icc.mpr ab.le)).2
      (far b (right_mem_Icc.mpr ab.le)).2 (norm_nonneg _) (by norm_num)
  rw [density,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,div_le_iff₀ (by linarith [(far t ht).1] : 0 < ‖z-t‖)]
  linarith [(far t ht).1]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Swept.axis_dom (h : Swept a b k m μ ν ξ branch)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) : Dom μ id 1 (5/3) a b := by
  intro S hs
  rw [one_mul,preimage_id,h.swept S hs]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  have g := norm_integral_le_of_norm_le_const (μ := ξ)
    (f := fun z => ∫ θ in point a b ⁻¹' S, density branch z (point a b θ) ∂law)
    (C := 5/3*law.real (point a b ⁻¹' S)) (by
      filter_upwards [h.unit,h.root] with z hz e
      have u := norm_integral_le_of_norm_le_const (μ := law.restrict (point a b ⁻¹' S))
        (f := fun θ => density branch z (point a b θ)) (C := 5/3)
        (Filter.Eventually.of_forall fun θ => density_bound lo ab hi hz e (inside ab θ))
      simpa [measureReal_def,mul_comm] using u)
  simpa [measureReal_def] using g

omit [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Swept.circle_dom (h : Swept a b k m μ ν ξ branch) :
    Dom ν (fun x => (chart x).re) m ((k:ℝ)+m) (-1) 1 := by
  intro S hs
  rw [← h.complement S hs]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) measureReal_nonneg)

def costBound (a b : ℝ) (k m : ℕ) :=
  (k:ℝ)*(5/3 * (2*√(2/(b-a)))) + ((k:ℝ)+m)*2

theorem Swept.small (h : Swept a b k m μ ν ξ branch)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    Small k m μ ν (costBound a b k m) :=
  small_of_dom ab (by norm_num) (by positivity) (h.axis_dom lo ab hi) h.circle_dom

#print axioms density_bound
#print axioms Swept.axis_dom
#print axioms Swept.small
end
end Passive.Nodes
