import Passive.LandenBranch

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem lift_law (ν : Measure I.folded.X) [IsProbabilityMeasure ν] :
    ∃ μ : Measure I.normal.X, IsProbabilityMeasure μ ∧ μ.map I.flip = μ ∧ μ.map I.fold = ν := by
  obtain ⟨f,m,h⟩ := I.branch
  let μ := ν.map f
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map m.measurable.aemeasurable
  have a := I.flip_cont.measurable
  have b := I.fold_cont.measurable
  letI : IsProbabilityMeasure (μ.map I.flip) := Measure.isProbabilityMeasure_map a.aemeasurable
  let c := ENNReal.ofReal (1/2)
  have double : c+c = 1 := by
    unfold c
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨c • (μ + μ.map I.flip),⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,smul_eq_mul,
      mul_add,mul_one,double]
  · rw [Measure.map_smul,Measure.map_add _ _ a,Measure.map_map a a,
      show I.flip ∘ I.flip = id from funext I.flip_flip,Measure.map_id,add_comm]
  have d : μ.map I.fold = ν := by
    unfold μ
    rw [Measure.map_map b m.measurable,show I.fold ∘ f = id from funext h,Measure.map_id]
  rw [Measure.map_smul,Measure.map_add _ _ b,Measure.map_map b a,
    show I.fold ∘ I.flip = I.fold from funext I.fold_flip,d,smul_add,← add_smul,double,one_smul]

#print axioms lift_law
end
end Passive.Ellipse.Rim
