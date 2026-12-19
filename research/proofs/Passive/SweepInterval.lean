import Passive.SweepBoundary

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc
open scoped ComplexConjugate
variable {a b : ℝ} {r : ℂ}

theorem reflect_logs (hr : ‖r‖ < 1) (y : ℝ) :
    logs (phase y) r = log ‖den r y‖ := by
  have e : ‖1-phase y*conj r‖ = ‖1-r*phase (-y)‖ := by
    rw [← Complex.norm_conj (1-phase y*conj r),map_sub,map_one,map_mul,
      phase_conj,starRingEnd_self_apply,mul_comm]
  rw [logs,e,mul_comm (phase y),factor,norm_mul,log_mul
    (norm_ne_zero_iff.mpr (nonzero hr _)) (norm_ne_zero_iff.mpr (nonzero hr _))]

def lineLog (a b y : ℝ) (x : Phase) := log |point a b y-point a b x.val|

theorem line_eq (ab : a < b) (y : ℝ) :
    ∀ᵐ x ∂angles, lineLog a b y x = log ((b-a)/4) + log ‖den (phase y) x.val‖ := by
  filter_upwards [(singular y).1] with x hx
  have l : 0 < (b-a)/4 := by linarith
  rw [lineLog,← log_mul l.ne' hx.ne',den_circle,ray,ray,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc,← abs_of_pos (show 0 < (b-a)/4*2 by linarith),
    ← abs_mul]
  unfold point
  ring_nf

theorem line_int (ab : a < b) (y : ℝ) : Integrable (lineLog a b y) angles :=
  ((integrable_const (log ((b-a)/4))).add (singular y).2).congr
    ((line_eq ab y).mono fun _ h => h.symm)

theorem product_int {f g : Phase → ℝ} (hf : Continuous f) (hg : Integrable g angles) :
    Integrable (fun x => f x * g x) angles := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hg.bdd_mul hf.aestronglyMeasurable ⟨C,fun x => h x (Set.mem_univ _)⟩

theorem line_integral (ab : a < b) (hr : ‖r‖ < 1) (y : ℝ) :
    (∫ x, series r x.val * lineLog a b y x ∂angles) = log ((b-a)/4) + log ‖den r y‖ := by
  have c : Continuous (fun x : Phase => series r x.val) :=
    (series_cont hr).comp continuous_subtype_val
  rw [← reflect_logs hr,← boundary hr]
  have e := integral_congr_ae (μ := angles) (f := fun x => series r x.val * lineLog a b y x)
    ((line_eq ab y).mono fun x hx => congrArg (series r x.val * ·) hx)
  rw [e]
  simp_rw [mul_add]
  rw [integral_add ((int _ c).mul_const _) (product_int c (singular y).2),integral_mul_const,
    normalized hr,one_mul]

#print axioms line_int
#print axioms line_integral
end
end Passive.Sweep
