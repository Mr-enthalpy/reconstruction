import Passive.RimFields
import Passive.RimTangent

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Filter Set

theorem disk_pair {s t : ℝ} (hs : 0 ≤ s) (hi : s ≤ 1/4) (ht : 0 ≤ t) (hj : t ≤ 1/4) :
    (∫ x, kept 1 t (cos x.val)*cross s x ∂angles) = log (1-s*t) := by
  have a : ‖(s:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]; linarith
  have b : ‖(t:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]; linarith
  have c : 0 < 1-s*t := by nlinarith
  have e (x : Phase) : cross s x = log ‖den s x.val‖ / 2 := by
    rw [cross_eq,show den s x.val = ((distSq s (cos x.val):ℝ):ℂ) by
      unfold den distSq; push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (dist_pos hs hi (cos_le_one _))]
  have f (x : Phase) : kept 1 t (cos x.val) = series t x.val := by
    rw [kept_edge ht hj (cos_le_one _),series,show den t x.val = ((distSq t (cos x.val):ℝ):ℂ) by
      unfold den distSq; push_cast; rfl,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
  simp_rw [e,f,← mul_div_assoc]
  rw [integral_div,log_moment a b,logs,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos c]
  ring

namespace Band
variable (E : Band)

theorem disk_test (x : Phase) :
    pairWith E.coupling (E.q rightEnd) x =
      ∫ z, (E.line rightEnd).val z * log (1-E.t x*E.t z) ∂angles := by
  let f := fun y z => E.retained ((rightEnd,z),y) * E.p (rightEnd,z) * cross (E.t x) y
  have c := E.retained_cont
  have d := cross_cont (E.t_lo x) (E.t_hi x)
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    (show Continuous (Function.uncurry f) by unfold f Function.uncurry; fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · simp only [f,pairWith,coupling,q,integral_mul_const]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [f,mul_comm (E.retained _) (E.p _),mul_assoc,integral_const_mul]
    exact congrArg (E.p (rightEnd,z) * ·) (disk_pair (E.t_lo x) (E.t_hi x) (E.t_lo z) (E.t_hi z))

#print axioms disk_test
end Band
end
end Passive.Sweep
