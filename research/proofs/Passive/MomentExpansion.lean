import Passive.MomentTail
import Passive.MomentWeight

namespace Passive.Aperture
noncomputable section
open Real MeasureTheory
variable {u s h : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def skewSlope (m : ℤ) := oddTerm (m-1)-oddTerm (m+1)
def meanSlope (m : ℤ) := evenTerm (m-1)-evenTerm (m+1)
def third (μ : Measure ℝ) := ∫ u, u^3 ∂μ
def skew (μ : Measure ℝ) := third μ / second μ
def remainder (μ : Measure ℝ) (m : ℤ) :=
  cross μ m - profile m - skew μ * skewSlope m + mean μ * meanSlope m

theorem slope_formula (m : ℤ) :
    skewSlope m = if m.natAbs = 1 then (m:ℝ)*(1/4-curvature)
      else -4*(m:ℝ)/((m:ℝ)^2-1)^2 := by
  by_cases a : m-1 = 0
  · norm_num [show m=1 by omega,skewSlope,oddTerm,weight]; ring
  by_cases b : m+1 = 0
  · norm_num [show m= -1 by omega,skewSlope,oddTerm,weight]; ring
  have x : (m:ℝ)-1 ≠ 0 := by exact_mod_cast a
  have y : (m:ℝ)+1 ≠ 0 := by exact_mod_cast b
  have z : (m:ℝ)^2-1 ≠ 0 := by rw [show (m:ℝ)^2-1=(m-1:ℝ)*(m+1) by ring]; exact mul_ne_zero x y
  simp only [skewSlope,oddTerm,weight,if_neg a,if_neg b,if_neg (show m.natAbs ≠ 1 by omega)]
  push_cast
  field_simp
  ring

theorem local_expansion (m : ℤ) (hu : |u| ≤ h) (hs : |s| ≤ h) (hh : h ≤ 1/4) :
    |fringe m u-s*(light (m-1) u-light (m+1) u) -
      (u-s)*(spike (m-1)-spike (m+1)) - u^2*(profile m-s*meanSlope m) -
      u^3*skewSlope m| ≤ 14*h^2*pairWeight m*u^2 := by
  have b : |light 0 u-1| ≤ 5*h^2 := by
    apply (sinc_bounds (hu.trans hh)).1.trans
    rw [← sq_abs u]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2) (by norm_num)
  have e := mul_le_mul b (profile_bound m) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at e
  have r := abs_le.mp (flux_residual (m-1) hu hs hh)
  have l := abs_le.mp (flux_residual (m+1) hu hs hh)
  have r₁ := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (sq_nonneg u)
  have r₂ := mul_le_mul_of_nonneg_left (abs_le.mp e).2 (sq_nonneg u)
  rw [difference]
  unfold flux fluxCorrection at r l
  unfold skewSlope meanSlope
  unfold profile pairWeight at r₁ r₂ ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem third_int (p : Supported μ h) : Integrable (fun u => u^3) μ := by
  apply Integrable.of_bound (by fun_prop) (h^3)
  filter_upwards [p.box] with u hu
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hu _

theorem integrated_expansion (p : Supported μ h) (m : ℤ) :
    |raw μ m-second μ*(profile m-mean μ*meanSlope m)-third μ*skewSlope m| ≤
      14*h^2*pairWeight m*second μ := by
  have li := (light_int (μ := μ) (m-1)).sub (light_int (m+1))
  have a := (fringe_int (μ := μ) m).sub (li.const_mul (mean μ))
  have c := ((first_int p).sub (integrable_const (mean μ))).mul_const (spike (m-1)-spike (m+1))
  have e := (moment_int p).mul_const (profile m-mean μ*meanSlope m)
  have t := (third_int p).mul_const (skewSlope m)
  have b := integral_bound (((a.sub c).sub e).sub t) ((moment_int p).const_mul (14*h^2*pairWeight m))
    (p.box.mono fun u hu => local_expansion m hu (mean_le p) p.small)
  rw [integral_sub' ((a.sub c).sub e) t,integral_sub' (a.sub c) e,integral_sub' a c,
    integral_sub' (fringe_int _) (li.const_mul _),integral_const_mul,integral_sub' (light_int _)
    (light_int _),integral_mul_const,integral_sub' (first_int p) (integrable_const _),
    integral_mul_const,integral_mul_const,integral_const_mul] at b
  simpa [mean,power,interference,second,raw,third] using b

theorem remainder_bound (p : Supported μ h) (hr : 0 < second μ) (m : ℤ) :
    |remainder μ m| ≤ 14*h^2*pairWeight m := by
  have a := integrated_expansion p m
  rw [remainder,cross,if_neg hr.ne',skew,← mul_le_mul_iff_left₀ hr,← abs_of_pos hr,← abs_mul]
  rw [abs_of_pos hr]
  convert a using 2
  field_simp
  ring

theorem equation61 (p : Supported μ h) (hr : 0 < second μ) :
    Summable (fun j => |remainder μ j|) ∧ (∑' j, |remainder μ j|) ≤ 140*h^2 ∧
    ∀ d n : ℕ, Split.Cap (crop d n (remainder μ)) (140*h^2) := by
  obtain ⟨a,b,c⟩ := pair_control (by positivity : 0 ≤ 14*h^2) (remainder_bound p hr)
  rw [show 140*h^2 = 14*h^2*10 by ring]
  exact ⟨a,b,c.bound⟩

#print axioms slope_formula
#print axioms equation61
end
end Passive.Aperture
