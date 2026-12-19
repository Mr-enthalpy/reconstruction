import Passive.GaussPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set

/-- Complete elliptic integral of the first kind in the modulus convention. -/
def K (k : ℝ) := ∫ t in Ioo (0:ℝ) (π/2), (√(1-k^2*sin t^2))⁻¹

def cotangent (t : ℝ) := tan (π/2-t)
abbrev arc := Ioo (0:ℝ) (π/2)

theorem cot_range : cotangent '' arc = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t,h,rfl⟩
    exact tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.2]) (by linarith [h.1])
  intro h
  have a := arctan_pos.mpr (show 0 < x from h)
  have b := arctan_lt_pi_div_two x
  exact ⟨π/2-arctan x,⟨by linarith,by linarith⟩,
    by rw [cotangent,sub_sub_cancel,tan_arctan]⟩

theorem cot_inj : InjOn cotangent arc := by
  have u (x) (h : x ∈ arc) : π/2-x ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [h.2,pi_pos],by linarith [h.1]⟩
  intro x hx y hy g
  linarith [strictMonoOn_tan.injOn (u x hx) (u y hy) g]

theorem cot_deriv (t : ℝ) (h : t ∈ arc) :
    HasDerivWithinAt cotangent (-(1/sin t^2)) arc t := by
  have a : 0 < cos (π/2-t) := cos_pos_of_mem_Ioo
    ⟨by linarith [h.2,pi_pos],by linarith [h.1]⟩
  have j := (hasDerivAt_tan a.ne').comp t ((hasDerivAt_id' t).const_sub (π/2))
  rw [cos_pi_div_two_sub,mul_neg_one] at j
  exact j.hasDerivWithinAt

theorem cot_weight {k y : ℝ} (e : k^2+y^2 = 1) (t : ℝ) (h : t ∈ arc) :
    |-(1/sin t^2)| • weight 1 y (cotangent t) = (√(1-k^2*sin t^2))⁻¹ := by
  have p : 0 < sin t := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])
  have u := sin_sq_add_cos_sq t
  have j : cotangent t = cos t/sin t := by
    rw [cotangent,tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
  have r : (cos t/sin t)^2+1^2 = 1/sin t^2 := by field_simp; linarith
  have s : (cos t/sin t)^2+y^2 = (1-k^2*sin t^2)/sin t^2 := by
    field_simp
    linarith [congrArg (fun x : ℝ => x*sin t^2) e]
  have l : 0 ≤ 1-k^2*sin t^2 := by
    linarith [congrArg (fun x : ℝ => x*sin t^2) e,sq_nonneg (cos t),
      mul_nonneg (sq_nonneg y) (sq_nonneg (sin t))]
  rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/sin t^2),weight,j,r,s,
    div_mul_div_comm,one_mul,← sq (sin t^2),sqrt_div l,sqrt_sq (sq_nonneg _),
    inv_div,← mul_div_assoc,one_div,inv_mul_cancel₀ (pow_pos p 2).ne',one_div]

theorem K_eq {k y : ℝ} (e : k^2+y^2 = 1) : K k = P 1 y := by
  have m := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo cot_deriv cot_inj
    (weight 1 y)
  rw [cot_range] at m
  exact (setIntegral_congr_fun measurableSet_Ioo (cot_weight e)).symm.trans m.symm

#print axioms K_eq
end
end Passive.Period
