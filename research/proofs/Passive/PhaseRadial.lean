import Passive.PhaseSymbol

namespace Passive.Aperture
noncomputable section
open Real MeasureTheory

theorem radial_log {z : ℂ} (h : ‖z‖ ≤ 1/2) :
    |log ‖1+z‖-z.re| ≤ 3*‖z‖^2 := by
  have k : |‖1+z‖-1| ≤ ‖z‖ := by simpa using abs_norm_sub_norm_le (1+z) 1
  have r := abs_le.mp k
  have p : 0 < ‖1+z‖ := by linarith
  have s : ‖1+z‖^2 = 1+‖z‖^2+2*z.re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq z]
    simp
  have a := log_le_sub_one_of_pos p
  have b := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at b
  have e : ‖1+z‖⁻¹ - 1 ≤ 1-‖1+z‖ + 2*(‖1+z‖-1)^2 := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (show 0 ≤ 2*‖1+z‖-1 by linarith) (sq_nonneg (‖1+z‖-1))]
  have j : (‖1+z‖-1)^2 ≤ ‖z‖^2 := by nlinarith [sq_abs (‖1+z‖-1),abs_nonneg (‖1+z‖-1)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖z‖]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ} {w : ℂ}

def quotient (μ : Measure ℝ) (w : ℂ) :=
  symbol (interference μ) w / symbol (power μ) w

theorem quotient_control (p : Supported μ h) (hc : mean μ = 0) (hs : h ≤ 1/100)
    (hw : ‖w‖ = 1) :
    1/2 ≤ ‖symbol (power μ) w‖ ∧
    ‖quotient μ w - (second μ:ℂ)*symbol profile w‖ ≤ 1200*h*second μ ∧
    ‖quotient μ w‖ ≤ 22*second μ := by
  let H := symbol (power μ) w
  let D := (second μ:ℂ)*symbol profile w
  have r := moment_bounds p
  have hn := (abs_nonneg _).trans (mean_le p)
  have u : ‖H-1‖ ≤ 40*second μ := (light_symbol p hw).2
  have a : 1/2 ≤ ‖H‖ := by
    have e := abs_norm_sub_norm_le H 1
    rw [norm_one] at e
    nlinarith [(abs_le.mp e).1,r.2]
  have d : ‖D‖ ≤ 10*second μ := by
    unfold D
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg r.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ((wave_control hw profile_mass.1).2.trans profile_mass.2) r.1
  have b : ‖quotient μ w-D‖ ≤ 1200*h*second μ := by
    have pos : 0 < ‖H‖ := by linarith
    have eq : quotient μ w-D = (symbol (interference μ) w-D-D*(H-1))/H := by
      change _ / H - _ = _
      have := norm_pos_iff.mp pos
      field_simp
      ring
    rw [eq,norm_div,div_le_iff₀ pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have m := mul_le_mul d u (norm_nonneg _) (by have := r.1;positivity)
    have e : second μ ≤ h := by nlinarith [r.2]
    have j : ‖symbol (interference μ) w-D‖ ≤ 180*h*second μ := (fringe_symbol p hw hc).2
    nlinarith [mul_le_mul_of_nonneg_right e r.1,mul_le_mul_of_nonneg_left a (mul_nonneg hn r.1)]
  exact ⟨a,b,by nlinarith [norm_sub_norm_le (quotient μ w) D,mul_le_mul_of_nonneg_right hs r.1]⟩

#print axioms radial_log
#print axioms quotient_control
end
end Passive.Aperture
