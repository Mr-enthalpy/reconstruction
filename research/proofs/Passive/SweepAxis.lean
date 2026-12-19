import Passive.SweepProfile

namespace Passive.Sweep
noncomputable section
open Real Set MeasureTheory Arc

def liftCircle (y : Phase) := phase y.val
theorem lift_cont : Continuous liftCircle := by unfold liftCircle phase; fun_prop

theorem root_meas : Measurable root := by
  rw [show root = fun z => (halfRoot z:ℂ) + ((z.im/(2*halfRoot z):ℝ):ℂ)*Complex.I by
    funext z; exact (Complex.re_add_im (root z)).symm]
  unfold halfRoot
  fun_prop

theorem branch_meas (a b : ℝ) : Measurable (branch a b) := by
  have c := root_meas
  unfold branch pole small initial
  fun_prop

namespace Band
variable (E : Band) (u : Param)
def μ := (E.line u).lawP.map E.t
def ξ := (E.outer u).lawP.map liftCircle
instance : IsProbabilityMeasure (E.μ u) := Measure.isProbabilityMeasure_map E.ct.measurable.aemeasurable
instance : IsProbabilityMeasure (E.ξ u) := Measure.isProbabilityMeasure_map lift_cont.measurable.aemeasurable

theorem on_circle : ∀ᵐ z ∂E.ξ u, ‖z‖ = 1 := by
  rw [ξ,ae_map_iff lift_cont.measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact Filter.Eventually.of_forall fun y => unit_phase y.val

theorem swept (S : Set ℝ) (h : MeasurableSet S) :
    (E.μ u).real S =
    ∫ z, (∫ θ in point E.a E.b ⁻¹' S,
      Nodes.density (branch E.a E.b) z (point E.a E.b θ) ∂law) ∂E.ξ u := by
  let g := fun v : ℂ × ℝ => Nodes.density (branch E.a E.b) v.1 (point E.a E.b v.2)
  have c := branch_meas E.a E.b
  have mg : Measurable g := by unfold g Nodes.density point; fun_prop
  have j := StronglyMeasurable.integral_prod_right'
    (ν := law.restrict (point E.a E.b ⁻¹' S)) mg.stronglyMeasurable
  let f := fun x y => (E.outer u).val y * E.β (y,x)
  have b := E.cβ
  have p := (E.outer u).cont
  have cf : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have i : Integrable (Function.uncurry f) ((angles.restrict (E.t ⁻¹' S)).prod angles) :=
    cf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [μ,Profile.mapped _ E.ct.measurable h,ξ,
    integral_map lift_cont.measurable.aemeasurable j.aestronglyMeasurable,Profile.integral]
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => E.return_line u x)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have m : Measurable (point E.a E.b) := by unfold point; fun_prop
  dsimp only [f,g]
  rw [integral_const_mul,← integral_indicator (m h),← integral_indicator (E.ct.measurable h)]
  congr 1
  refine Eq.trans ?_ (angle_integral _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : point E.a E.b x.val ∈ S
  · simp [t,hx,β,arc,liftCircle]
  · simp [t,hx]

#print axioms on_circle
#print axioms swept
end Band
end
end Passive.Sweep
