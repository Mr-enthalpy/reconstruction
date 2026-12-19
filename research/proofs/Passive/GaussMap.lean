import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {p x : ℝ}

def gauss (p x : ℝ) := (x-p/x)/2

theorem gauss_deriv (p : ℝ) (hx : 0 < x) :
    HasDerivAt (gauss p) ((x^2+p)/(2*x^2)) x := by
  have t := ((hasDerivAt_id' x).sub ((hasDerivAt_const x p).div (hasDerivAt_id' x) hx.ne')).div_const 2
  convert t using 1
  field_simp
  ring

theorem gauss_inj (hp : 0 < p) : InjOn (gauss p) (Ioi 0) := by
  suffices StrictMonoOn (gauss p) (Ioi 0) from this.injOn
  intro u hu v hv h
  have k := div_le_div_of_nonneg_left hp.le (show 0 < u from hu) h.le
  unfold gauss
  linarith

theorem gauss_image (hp : 0 < p) : gauss p '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun y => ?_
  have h : 0 < y^2+p := by positivity
  have r := sq_sqrt h.le
  have u : 0 < y+√(y^2+p) := by nlinarith [sqrt_nonneg (y^2+p)]
  refine ⟨_,u,?_⟩
  unfold gauss
  field_simp
  nlinarith

#print axioms gauss_image
end
end Passive.Period
