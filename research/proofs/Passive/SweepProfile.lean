import Passive.SweepBalance

namespace Passive.Sweep
noncomputable section
open Real Set MeasureTheory Arc

theorem angles_map : angles.map Subtype.val = law := by
  ext S h
  have g := angle_integral (S.indicator (1 : ℝ → ℝ))
  rw [integral_indicator_one h] at g
  have s := measurable_subtype_coe (α := ℝ) (p := fun x => x ∈ Phase)
  have e : (angles.map Subtype.val).real S = law.real S := by
    rw [← integral_indicator_one h,integral_map (f := S.indicator (1 : ℝ → ℝ)) s.aemeasurable
      ((stronglyMeasurable_const.indicator h).aestronglyMeasurable)]
    exact g
  haveI := Measure.isProbabilityMeasure_map (μ := angles) s.aemeasurable
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

theorem angle_pos : ∀ᵐ x ∂angles, 0 < x.val := by
  have e : ∀ᵐ x ∂law, 0 < x := by
    rw [ae_iff,law,Measure.smul_apply,Measure.restrict_apply (show MeasurableSet {x : ℝ | ¬0 < x} from measurableSet_Ioi.compl)]
    have l : {x : ℝ | ¬ 0 < x} ∩ Ioc 0 π = ∅ := by ext x; simp; grind
    rw [l,measure_empty,smul_zero]
  rw [← angles_map,ae_map_iff measurable_subtype_coe.aemeasurable
    (show MeasurableSet {x : ℝ | 0 < x} from measurableSet_Ioi)] at e
  exact e

namespace Profile
variable (p : Profile)
def lawP := angles.withDensity fun x => ENNReal.ofReal (p.val x)

theorem integral (g : Phase → ℝ) :
    (∫ x, g x ∂p.lawP) = ∫ x, p.val x*g x ∂angles := by
  rw [lawP,integral_withDensity_eq_integral_toReal_smul p.cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.pos _),smul_eq_mul]

instance : IsProbabilityMeasure p.lawP := by
  have e := p.integral (fun _ => 1)
  simp [measureReal_def,p.mass] at e
  have n : p.lawP univ ≠ ⊤ := by intro h; simp [h] at e
  constructor
  rw [← ENNReal.ofReal_toReal n,e,ENNReal.ofReal_one]

theorem mapped {X : Type} [MeasurableSpace X] {f : Phase → X}
    (hf : Measurable f) {S : Set X} (h : MeasurableSet S) :
    (p.lawP.map f).real S = ∫ x in f ⁻¹' S, p.val x ∂angles := by
  rw [measureReal_def,Measure.map_apply hf h,← measureReal_def,
    ← integral_indicator_one (hf h),integral,← integral_indicator (hf h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases s : x ∈ f ⁻¹' S <;> simp [s]

end Profile
#print axioms angles_map
#print axioms Profile.mapped
end
end Passive.Sweep
