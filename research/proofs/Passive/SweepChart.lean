import Passive.SweepProfile

namespace Passive.Sweep
noncomputable section
open Real Set MeasureTheory Arc Nodes

def proj (x : Phase) := -cos x.val
def coord (x : Phase) := sin x.val / (1-cos x.val)

theorem coord_meas : Measurable coord := by unfold coord; fun_prop

theorem reflect (x : Phase) (hx : 0 < x.val) :
    (chart (coord x)).re = proj x ∧ (chart (-coord x)).re = proj x := by
  have c : cos x.val < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl x.property.2 hx
  have s : sin x.val ^ 2 = 1-cos x.val^2 := by linarith [sin_sq_add_cos_sq x.val]
  have h : 0 < 1-cos x.val := by linarith
  have e : (chart (coord x)).re = proj x := by
    change (1-coord x^2)/(1+coord x^2) = -cos x.val
    rw [div_eq_iff (by positivity)]
    unfold coord
    rw [div_pow,s]
    field_simp
    ring
  exact ⟨e, by simpa [chart] using e⟩

theorem uniform (S : Set ℝ) (h : MeasurableSet S) :
    angles.real (proj ⁻¹' S) = law.real (point (-1) 1 ⁻¹' S) := by
  have a : Measurable proj := by unfold proj; fun_prop
  have b : Measurable (point (-1) 1) := by unfold point; fun_prop
  let g := (point (-1) 1 ⁻¹' S).indicator (1 : ℝ → ℝ)
  rw [← integral_indicator_one (a h),← integral_indicator_one (b h)]
  have e : (proj ⁻¹' S).indicator (1 : Phase → ℝ) = fun x => g (π-x.val) := by
    funext x
    have eq : point (-1) 1 (π-x.val) = proj x := by
      unfold point proj
      rw [Real.cos_pi_sub]
      ring
    have same : π-x.val ∈ point (-1) 1 ⁻¹' S ↔ proj x ∈ S := by
      change point (-1) 1 (π-x.val) ∈ S ↔ _
      rw [eq]
    by_cases l : proj x ∈ S
    · exact (indicator_of_mem (show x ∈ proj ⁻¹' S from l) _).trans
        (indicator_of_mem (show π-x.val ∈ point (-1) 1 ⁻¹' S from same.mpr l) (1 : ℝ → ℝ)).symm
    exact (indicator_of_notMem (show x ∉ proj ⁻¹' S from l) _).trans
        (indicator_of_notMem (show π-x.val ∉ point (-1) 1 ⁻¹' S from mt same.mp l) _).symm
  rw [e,angle_integral (fun x => g (π-x)),law_avg,law_avg,Cosine.avg,Cosine.avg,
    intervalIntegral.integral_comp_sub_left g π,sub_self,sub_zero]

namespace Profile
variable (p : Profile)

def pair : Measure ℝ := ENNReal.ofReal (1/2) •
  (p.lawP.map coord + p.lawP.map (fun x => -coord x))

instance : IsProbabilityMeasure p.pair := by
  constructor
  rw [pair,Measure.smul_apply,Measure.add_apply,Measure.map_apply coord_meas MeasurableSet.univ,
    Measure.map_apply coord_meas.neg MeasurableSet.univ]
  simp only [preimage_univ,measure_univ,smul_eq_mul]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem project (S : Set ℝ) (h : MeasurableSet S) :
    p.pair.real {x | (chart x).re ∈ S} = ∫ x in proj ⁻¹' S, p.val x ∂angles := by
  let T := {x | (chart x).re ∈ S}
  have ht : MeasurableSet T := (show Measurable (fun x => (chart x).re) by
    change Measurable (fun x : ℝ => (1-x^2)/(1+x^2)); fun_prop) h
  have e (f : Phase → ℝ) (m : Measurable f) (j : ∀ x : Phase, 0 < x.val → (chart (f x)).re = proj x) :
      (p.lawP.map f).real T = ∫ x in proj ⁻¹' S, p.val x ∂angles := by
    rw [p.mapped m ht,← integral_indicator (m ht),← integral_indicator
      ((show Measurable proj by unfold proj; fun_prop) h)]
    apply integral_congr_ae
    filter_upwards [angle_pos] with x hx
    have e : x ∈ f ⁻¹' T ↔ x ∈ proj ⁻¹' S := by
      change (chart (f x)).re ∈ S ↔ proj x ∈ S
      rw [j x hx]
    by_cases l : x ∈ proj ⁻¹' S
    · exact (indicator_of_mem (e.mpr l) _).trans (indicator_of_mem l _).symm
    exact (indicator_of_notMem (mt e.mp l) _).trans (indicator_of_notMem l _).symm
  haveI := Measure.isProbabilityMeasure_map (μ := p.lawP) coord_meas.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := p.lawP) coord_meas.neg.aemeasurable
  change p.pair.real T = _
  rw [pair,measureReal_def,Measure.smul_apply,Measure.add_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def,← measureReal_def,e _ coord_meas (fun x hx => (reflect x hx).1),
    e _ coord_meas.neg (fun x hx => (reflect x hx).2)]
  ring

#print axioms project
end Profile
#print axioms uniform
end
end Passive.Sweep
