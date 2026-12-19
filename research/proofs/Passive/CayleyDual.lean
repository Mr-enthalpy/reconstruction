import Passive.CayleyUnique

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

def inversePeak (μ : Measure I.X) := ∫ x, (cayley x.val)⁻¹ ∂μ

theorem normalized (a : I.a = 0) : I.normal = I := by
  cases I
  simp_all [normal,R,radius]

theorem flip_peak (q : I.R ≤ 1/3) {μ : Measure I.normal.X} [IsProbabilityMeasure μ]
    (h : I.normal.minimizing μ) :
    I.normal.peakVal = cayley I.R * I.normal.inversePeak μ := by
  letI : IsProbabilityMeasure (μ.map I.flip) :=
    Measure.isProbabilityMeasure_map I.flip_cont.measurable.aemeasurable
  rw [← I.normal.peak_unique rfl q (I.flip_min h),peak,inversePeak,
    integral_map I.flip_cont.measurable.aemeasurable I.normal.C_cont.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [I.flip_spec,div_eq_mul_inv])

theorem inverse_peak (a : I.a = 0) (q : I.b ≤ 1/3)
    {μ : Measure I.X} [IsProbabilityMeasure μ] (h : I.minimizing μ) :
    I.peakVal = cayley I.b * I.inversePeak μ := by
  have g : I.R = I.b := by simp [R,radius,a]
  have j : ∀ ν : Measure I.normal.X, IsProbabilityMeasure ν → I.normal.minimizing ν →
      I.normal.peakVal = cayley I.R * I.normal.inversePeak ν :=
    fun _ _ k => I.flip_peak (g.le.trans q) k
  rw [I.normalized a,g] at j
  exact j μ inferInstance h

theorem point_fold (x : I.normal.X) :
    (1-I.R)*(cayley x.val+cayley (I.flip x).val) =
      2*(cayley (I.fold x).val)⁻¹ := by
  have a := box x
  have b := box (I.flip x)
  have p : 0 < 1-x.val := by linarith [a.2]
  have q : 0 < 1-(I.flip x).val := by linarith [b.2]
  have u : 0 < 1+x.val*(I.flip x).val := by linarith [mul_nonneg a.1 b.1]
  have v : 0 < 1+(I.flip x).val*x.val := by rwa [mul_comm (I.flip x).val]
  have d : (I.flip x).val = (I.R-x.val)/(1-x.val*I.R) := rfl
  rw [eq_div_iff (sep a.1 a.2 I.pos.le I.half).ne'] at d
  have m : (I.fold x).val = x.val*(I.flip x).val := rfl
  rw [m,cayley,cayley,cayley,inv_div]
  field_simp [u.ne',v.ne']
  linarith [congrArg (fun z : ℝ => x.val*(I.flip x).val*z) d]

#print axioms inverse_peak
#print axioms point_fold
end
end Passive.Ellipse.Rim
