import Passive.SweepInterval

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc
variable {a b : ℝ} {z : ℂ}

theorem point_log (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) (x : ℝ) :
    log ((b-a)/4) + log ‖den (pole a b z) x‖ =
    log ‖z-point a b x‖ + log ‖pole a b z‖ := by
  obtain ⟨q,p⟩ := center_eq lo ab hi hz
  have eq : z-(point a b x:ℂ) = half a b / (2*pole a b z) * den (pole a b z) x := by
    rw [show z-(point a b x:ℂ) = z-center a b-half a b*cos x by
      unfold point center half; push_cast; ring,q,den]
    field_simp
    ring
  have h : ‖half a b‖ = (b-a)/2 := by
    rw [show half a b = (((b-a)/2:ℝ):ℂ) by unfold half; push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hr : ‖pole a b z‖ < 1 := by linarith [unit_pole lo ab hi hz]
  have n : 0 < ‖den (pole a b z) x‖ := by
    rw [factor]
    exact norm_pos_iff.mpr (mul_ne_zero (nonzero hr _) (nonzero hr _))
  have v := norm_pos_iff.mpr p
  have l : 0 < b-a := sub_pos.mpr ab
  rw [eq,norm_mul,norm_div,h,norm_mul,Complex.norm_ofNat,← log_mul (by positivity) v.ne',
    ← log_mul (by positivity) n.ne']
  congr 1
  field_simp
  ring

theorem swept_point (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) (y : ℝ) :
    (∫ x, Nodes.density (branch a b) z (point a b x.val) * lineLog a b y x ∂angles) =
      log ‖z-point a b y‖ + log ‖pole a b z‖ := by
  have hr : ‖pole a b z‖ < 1 := by linarith [unit_pole lo ab hi hz]
  simp_rw [jacobi lo ab hi hz]
  exact (line_integral ab hr y).trans (point_log lo ab hi hz y)

#print axioms swept_point
end
end Passive.Sweep
