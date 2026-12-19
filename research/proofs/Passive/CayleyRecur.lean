import Passive.CayleyDual

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem half_step : I.folded.R ≤ I.R/2 := by
  rw [folded_R]
  nlinarith [I.s_half,I.spos,I.s_le]

theorem peak_step (q : I.R ≤ 1/3) :
    I.folded.peakVal = cayley I.folded.R * ((1-I.R)*I.normal.peakVal) := by
  obtain ⟨μ,i,a,h⟩ := I.even_law
  have u : I.normal.minimizing μ := h
  let ν := μ.map I.fold
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map I.fold_cont.measurable.aemeasurable
  have v : I.folded.minimizing ν := by
    intro n
    rw [I.double_energy,← I.invariant]
    exact (I.fold_cost a n).1.trans (mul_le_mul_of_nonneg_left (u n) (by norm_num))
  have b : I.folded.b = I.folded.R := I.folded_R.symm
  have l : I.folded.b ≤ 1/3 := by linarith [I.half_step]
  rw [I.folded.inverse_peak rfl l v,b,← I.normal.peak_unique rfl q u]
  congr 1
  have c : Continuous (fun z : I.folded.X => (cayley z.val)⁻¹) :=
    I.folded.C_cont.inv₀ fun z => (cayley_pos z).ne'
  have r : (∫ x, cayley (I.flip x).val ∂μ) = I.normal.peak μ := by
    rw [← integral_map I.flip_cont.measurable.aemeasurable
      I.normal.C_cont.aestronglyMeasurable,a,peak]
  have j := I.normal.C_cont.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have k : Integrable (fun x => cayley (I.flip x).val) μ := (I.normal.C_cont.comp I.flip_cont).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have f : (∫ x, (1-I.R)*(cayley x.val+cayley (I.flip x).val) ∂μ) =
      ∫ x, 2*(cayley (I.fold x).val)⁻¹ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall I.point_fold)
  rw [integral_const_mul,integral_add j k,integral_const_mul] at f
  rw [r] at f
  unfold inversePeak ν
  rw [integral_map I.fold_cont.measurable.aemeasurable c.aestronglyMeasurable]
  unfold peak at f ⊢
  linarith

def invariantPeak := I.normal.peakVal * Period.comp I.R * Period.P 1 (Period.comp I.R)

theorem peak_recur (q : I.R ≤ 1/3) : I.folded.invariantPeak = I.invariantPeak := by
  have a := I.pos
  have b : I.R < 1 := by linarith
  have g : Period.cross I.folded.R = I.R := by
    rw [Period.cross,folded_R,sqrt_sq I.spos.le,div_eq_iff (by positivity)]
    exact I.center_eq.symm
  have u := (Period.comp_bounds I.folded.pos (by linarith [I.folded.half])).1
  have h : Period.comp I.folded.R = √(1-I.R^2) := by
    have d := Period.dual I.folded.pos
    rw [g] at d
    rw [show 1-I.R^2 = Period.comp I.folded.R ^ 2 by linarith,sqrt_sq u.le]
  rw [invariantPeak,invariantPeak,I.folded.normalized rfl,I.peak_step q,
    Period.complement a b,← h,show cayley I.folded.R = (Period.comp I.folded.R)⁻¹
      by rw [cayley,Period.comp,inv_div]]
  rw [show Period.comp I.R = (1-I.R)/(1+I.R) from rfl]
  field_simp

#print axioms peak_step
#print axioms peak_recur
end
end Passive.Ellipse.Rim
