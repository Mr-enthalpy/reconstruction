import Passive.CrossError
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Continuous or atomic photosensitive response, without an assumption
of a symmetric, uniform, or even absolutely continuous density. -/
namespace Passive.Aperture
noncomputable section
open Finset
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}

def mean (μ : Measure ℝ) := ∫ u, u ∂μ
def second (μ : Measure ℝ) := ∫ u, u^2 ∂μ
def power (μ : Measure ℝ) (j : ℤ) := ∫ u, light j u ∂μ
def interference (μ : Measure ℝ) (m : ℤ) := ∫ u, fringe m u ∂μ
def raw (μ : Measure ℝ) (m : ℤ) :=
  interference μ m - mean μ*(power μ (m-1)-power μ (m+1))
def cross (μ : Measure ℝ) (m : ℤ) :=
  if second μ = 0 then profile m else raw μ m / second μ

structure Supported (μ : Measure ℝ) (h : ℝ) : Prop where
  box : ∀ᵐ u ∂μ, |u| ≤ h
  small : h ≤ 1/4

omit [IsProbabilityMeasure μ] in
theorem integral_bound {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (le : ∀ᵐ x ∂μ, |f x| ≤ g x) : |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae hf.norm hg
  simpa only [Real.norm_eq_abs] using le

theorem first_int (p : Supported μ h) : Integrable (fun u => u) μ := by
  apply Integrable.of_bound (by fun_prop) h
  simpa only [Real.norm_eq_abs] using p.box

theorem mean_le (p : Supported μ h) : |mean μ| ≤ h := by
  simpa [mean] using integral_bound (first_int p) (integrable_const h) p.box

theorem moment_int (p : Supported μ h) : Integrable (fun u => u^2) μ := by
  apply Integrable.of_bound (by fun_prop) (h^2)
  filter_upwards [p.box] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs u]
  exact pow_le_pow_left₀ (abs_nonneg _) hu _

theorem moment_bounds (p : Supported μ h) : 0 ≤ second μ ∧ second μ ≤ h^2 := by
  refine ⟨integral_nonneg (fun u => sq_nonneg u),?_⟩
  have e : second μ ≤ ∫ _ : ℝ, h^2 ∂μ := by
    apply integral_mono_ae (moment_int p) (integrable_const _)
    filter_upwards [p.box] with u hu
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  simpa using e

theorem light_int (j : ℤ) : Integrable (light j) μ := by
  apply Integrable.of_bound (by unfold light field; fun_prop) 1
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ light j u from sq_nonneg _)]
  exact light_le _ _

theorem fringe_int (m : ℤ) : Integrable (fringe m) μ := by
  apply Integrable.of_bound (by unfold fringe field; fun_prop) 2
  filter_upwards with u
  unfold fringe field
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)).trans
    (mul_le_of_le_one_right (by norm_num) (Real.abs_sinc_le_one _))

theorem power_error (p : Supported μ h) (j : ℤ) :
    |power μ j-spike j| ≤ 8*weight j*second μ := by
  have b := integral_bound ((light_int j).sub (integrable_const (spike j)))
    ((moment_int p).const_mul (8*weight j))
    (p.box.mono fun u hu => point_light j (hu.trans p.small))
  rw [integral_sub' (light_int _) (integrable_const _),integral_const_mul] at b
  simpa [power,second] using b

theorem raw_error (p : Supported μ h) (m : ℤ) :
    |raw μ m-second μ*profile m| ≤ 18*h*pairWeight m*second μ := by
  have li := (light_int (μ := μ) (m-1)).sub (light_int (m+1))
  have a := (fringe_int (μ := μ) m).sub (li.const_mul (mean μ))
  have c := ((first_int p).sub (integrable_const (mean μ))).mul_const (spike (m-1)-spike (m+1))
  have e := (moment_int p).mul_const (profile m)
  have b := integral_bound ((a.sub c).sub e) ((moment_int p).const_mul (18*h*pairWeight m))
    (p.box.mono fun u hu => point_cross m hu (mean_le p) p.small)
  rw [integral_sub' (a.sub c) e,integral_sub' a c,integral_sub' (fringe_int _) (li.const_mul _),
    integral_const_mul,integral_sub' (light_int _) (light_int _),integral_mul_const,
    integral_sub' (first_int p) (integrable_const _),integral_mul_const,integral_const_mul] at b
  simpa [mean,power,interference,second,raw] using b

theorem exact_cross (p : Supported μ h) (m : ℤ) :
    interference μ m = mean μ*(power μ (m-1)-power μ (m+1))+second μ*cross μ m := by
  have eq : raw μ m = second μ*cross μ m := by
    unfold cross
    split
    · have b := raw_error p m
      rw [‹second μ = 0›,mul_zero] at b
      rw [‹second μ = 0›]
      exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
    · rw [mul_div_cancel₀ _ ‹second μ ≠ 0›]
  unfold raw at eq
  linarith

theorem cross_error (p : Supported μ h) (m : ℤ) :
    |cross μ m-profile m| ≤ 18*h*pairWeight m := by
  unfold cross
  split
  · rw [sub_self,abs_zero]
    have hp := (abs_nonneg _).trans (mean_le p)
    exact mul_nonneg (by positivity) (add_pos (weight_pos _) (weight_pos _)).le
  · have hr := lt_of_le_of_ne (moment_bounds p).1 (Ne.symm ‹second μ ≠ 0›)
    rw [div_sub' hr.ne',abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact raw_error p m

#print axioms power_error
#print axioms exact_cross
#print axioms cross_error
end
end Passive.Aperture
