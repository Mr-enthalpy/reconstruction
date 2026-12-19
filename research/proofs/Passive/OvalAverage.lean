import Passive.OvalPull

namespace Passive.Ellipse
noncomputable section
open MeasureTheory Charge Real
open scoped ComplexConjugate
section
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem integ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sum_avg {F : ℕ → X → ℝ} {f : X → ℝ} {b : ℕ → ℝ}
    (cf : ∀ i, Continuous (F i)) (hb : Summable b) (h : ∀ i x, ‖F i x‖ ≤ b i)
    (q : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have u : Summable fun j => ∫ x, ‖F j x‖ ∂μ := by
    refine hb.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro i
    simpa using integral_mono (μ := μ) (integ (cf i).norm) (integrable_const (b i)) (h i)
  convert hasSum_integral_of_summable_integral_norm (fun i => integ (cf i)) u using 2
  exact funext fun x => (q x).tsum_eq.symm

theorem mean_abs {f : X → ℝ} (cf : Continuous f) {b : ℝ} (h : ∀ x, |f x| ≤ b) :
    |∫ x, f x ∂μ| ≤ b := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simpa using integral_mono (μ := μ) (integ cf.norm) (integrable_const b)
    (fun x => by simpa using h x : ∀ x, ‖f x‖ ≤ b)

end

/-- arcX is minus the real coordinate. Reflect the parameter circle as well. -/
def w (x : Charge.Angle) := -arcY x
def co (n : ℕ) (x : Charge.Angle) := (w x ^ n).re
def si (n : ℕ) (x : Charge.Angle) := (w x ^ n).im

@[fun_prop] theorem cw : Continuous w := by unfold w; fun_prop
@[fun_prop] theorem cco (n : ℕ) : Continuous (co n) := by unfold co; fun_prop
@[fun_prop] theorem csi (n : ℕ) : Continuous (si n) := by unfold si; fun_prop

theorem unit_w (x : Charge.Angle) : ‖w x‖ = 1 := by simp [w,arcY,Arc.unitCircle,Complex.norm_exp]

theorem co_le (n : ℕ) (x : Charge.Angle) : |co n x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow,unit_w,one_pow])

theorem si_le (n : ℕ) (x : Charge.Angle) : |si n x| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (by rw [norm_pow,unit_w,one_pow])

def liftAngle (x : Sweep.Phase) : Charge.Angle :=
  ⟨x.val,x.property.1,by linarith [x.property.2,pi_pos]⟩

def uniform := Sweep.angles.map liftAngle

instance : IsProbabilityMeasure uniform :=
  Measure.isProbabilityMeasure_map (by unfold liftAngle; fun_prop : Continuous liftAngle).measurable.aemeasurable

theorem ortho (n k : ℕ) :
    (∫ x, w x^n * conj (w x^k) ∂uniform) = if n=k then 1 else 0 := by
  let f (t : ℝ) := (-Arc.unitCircle t)^n * conj ((-Arc.unitCircle t)^k)
  have c : Continuous liftAngle := by unfold liftAngle; fun_prop
  rw [uniform,integral_map c.measurable.aemeasurable (by fun_prop :
    Continuous (fun x => w x^n * conj (w x^k))).aestronglyMeasurable]
  change (∫ x, f x.val ∂Sweep.angles) = _
  rw [Sweep.angle_integral]
  have m (t : ℝ) : f t = ((-1:ℂ)^n * (-1:ℂ)^k) *
      (Arc.unitCircle t ^ n * conj (Arc.unitCircle t ^ k)) := by
    unfold f
    rw [show -Arc.unitCircle t = -1*Arc.unitCircle t by ring, mul_pow,mul_pow,
      map_mul,map_pow,map_neg,map_one,map_pow]
    ring
  simp_rw [m]
  rw [integral_const_mul,Arc.circle_pair]
  split
  · subst k; rw [← mul_pow]; simp
  · ring

#print axioms sum_avg
#print axioms ortho
end
end Passive.Ellipse
