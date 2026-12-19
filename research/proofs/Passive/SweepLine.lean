import Passive.SweepReal

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Nodes Arc
variable (E : Band)

def interior (x : Phase) := pole E.a E.b (phase x.val)
def offset (u : Param) := ∫ y, E.q u y * log ‖E.interior y‖ ∂angles

theorem interior_cont : Continuous E.interior := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (pole_cont E.lo E.ab E.hi (unit_phase x.val)).comp
    (f := liftCircle) (lift_cont.continuousAt (x := x))

theorem offset_cont : Continuous (fun y => log ‖E.interior y‖) :=
  E.interior_cont.norm.log fun y => norm_ne_zero_iff.mpr
    (center_eq E.lo E.ab E.hi (unit_phase y.val)).2

theorem line_potential (u : Param) (x : ℝ) :
    logPot (E.μ u) axis (axis (point E.a E.b x)) =
      (∫ y, E.q u y * cross (point E.a E.b x) y ∂angles) + E.offset u := by
  let t := point E.a E.b x
  let f := fun z y => (E.outer u).val y * E.β (y,z) * lineLog E.a E.b x z
  have c := E.cβ
  have d := (E.outer u).cont
  have cf : Continuous (fun p : Phase × Phase => (E.outer u).val p.2 * E.β (p.2,p.1)) := by
    fun_prop
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    ((line_int E.ab x).comp_fst angles).bdd_mul cf.aestronglyMeasurable
      ⟨C,fun p => h p (Set.mem_univ _)⟩
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · rw [logPot,μ,integral_map E.ct.measurable.aemeasurable
      (by unfold axis; fun_prop : Measurable (fun z => log ‖axis (point E.a E.b x)-axis z‖)).aestronglyMeasurable,
      Profile.integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f]
    rw [integral_mul_const,E.return_line u z]
    congr 1
    rw [axis,axis,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rfl
  · have a := inside E.ab x
    have cc := cross_cont (E.lo.trans a.1) (a.2.trans E.hi)
    have oc := E.offset_cont
    have qc := E.q_cont u
    rw [offset,← integral_add (int _ (by fun_prop)) (int _ (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [f]
    simp_rw [mul_assoc]
    rw [integral_const_mul,← mul_add]
    exact congrArg ((E.outer u).val y * ·) (swept_point E.lo E.ab E.hi (unit_phase y.val) x)

#print axioms line_potential
end
end Passive.Sweep.Band
