import Passive.MomentSinc

namespace Passive.Aperture
noncomputable section
open MeasureTheory
variable {u h : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def intensityTerm (j : ℤ) (u : ℝ) :=
  if j = 0 then if u = 0 then -curvature else (light 0 u-1)/u^2
  else light 0 u/(u+j)^2

def interferenceTerm (m : ℤ) (u : ℝ) :=
  (u+↑(m-1))*intensityTerm (m-1) u - (u+↑(m+1))*intensityTerm (m+1) u

def centered (s : ℝ) (m : ℤ) (u : ℝ) :=
  interferenceTerm m u - s*(intensityTerm (m-1) u-intensityTerm (m+1) u)

theorem intensity_exact (j : ℤ) (hu : |u| ≤ 1/4) :
    light j u = spike j + u^2*intensityTerm j u := by
  by_cases p : j = 0
  · subst j
    by_cases z : u = 0
    · simp [z,light,field,spike]
    rw [intensityTerm,if_pos rfl,if_neg z,spike,if_pos rfl,mul_div_cancel₀ _ (pow_ne_zero _ z)]
    ring
  have a : u+(j:ℝ) ≠ 0 := by
    intro e
    have k : (j:ℝ) = -u := by linarith
    have g := integer_gap p
    rw [k,abs_neg] at g
    linarith
  rw [intensityTerm,if_neg p,spike,if_neg p,zero_add,← mul_div_assoc,
    eq_div_iff (pow_ne_zero _ a),mul_comm]
  exact squared j u

theorem centered_identity (m : ℤ) (s : ℝ) (hu : |u| ≤ 1/4) :
    fringe m u-s*(light (m-1) u-light (m+1) u) - (u-s)*(spike (m-1)-spike (m+1)) =
      u^2*centered s m u := by
  have g (j : ℤ) : (j:ℝ)*spike j = 0 := by unfold spike; split <;> simp_all
  rw [difference,intensity_exact _ hu,intensity_exact _ hu,centered,interferenceTerm]
  linear_combination g (m-1) - g (m+1)

theorem equation60 (p : Supported μ h) (hr : 0 < second μ) (m : ℤ) :
    Integrable (fun u => u^2/second μ * centered (mean μ) m u) μ ∧
    cross μ m = ∫ u, u^2/second μ * centered (mean μ) m u ∂μ := by
  let f := fun u => fringe m u-mean μ*(light (m-1) u-light (m+1) u) -
    (u-mean μ)*(spike (m-1)-spike (m+1))
  have j : (fun u => f u / second μ) =ᵐ[μ] (fun u => u^2/second μ * centered (mean μ) m u) := by
    filter_upwards [p.box] with u hu
    dsimp only [f]
    rw [centered_identity m _ (hu.trans p.small),div_mul_eq_mul_div]
  have li := (light_int (μ := μ) (m-1)).sub (light_int (m+1))
  have a := (fringe_int (μ := μ) m).sub (li.const_mul (mean μ))
  have c := ((first_int p).sub (integrable_const (mean μ))).mul_const (spike (m-1)-spike (m+1))
  refine ⟨((a.sub c).div_const (second μ)).congr j,?_⟩
  rw [← integral_congr_ae j,integral_div,cross,if_neg hr.ne']
  have e := integral_sub' a c
  rw [integral_sub' (fringe_int _) (li.const_mul _),integral_const_mul,
    integral_sub' (light_int _) (light_int _),integral_mul_const,
    integral_sub' (first_int p) (integrable_const _)] at e
  exact congrArg (fun y => y / second μ) (show raw μ m = ∫ u, f u ∂μ by
    simpa [mean,raw,interference,power,f] using e.symm)

#print axioms equation60
end
end Passive.Aperture
