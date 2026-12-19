import Passive.CayleyInvariant

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory
variable (I : Rim)

def threshold := π*cayley I.b/(2*Period.K (√(1-(cayley I.a/cayley I.b)^2)))

theorem shift_peak (q : I.R ≤ 1/3) {μ : Measure I.X} [IsProbabilityMeasure μ]
    (h : I.minimizing μ) : I.normal.peakVal = I.peak μ / cayley I.a := by
  let ν := μ.map I.shift
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map I.continuous_shift.measurable.aemeasurable
  have v : I.normal.minimizing ν := by
    intro n
    have c : Continuous (Prod.map I.shift I.shift) :=
      (I.continuous_shift.comp continuous_fst).prodMk (I.continuous_shift.comp continuous_snd)
    rw [I.invariant]
    refine le_trans (le_of_eq ?_) (h n)
    rw [costμ,costμ,show ν = μ.map I.shift from rfl,
      Measure.map_prod_map μ μ I.continuous_shift.measurable I.continuous_shift.measurable,
      integral_map c.measurable.aemeasurable (I.normal.K n).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      disk_move I.lo z.1.property.1 (z.1.property.2.trans I.hi)
        z.2.property.1 (z.2.property.2.trans I.hi) n)
  rw [← I.normal.peak_unique rfl q v,peak,peak,show ν = μ.map I.shift from rfl,
    integral_map I.continuous_shift.measurable.aemeasurable I.normal.C_cont.aestronglyMeasurable,
    ← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    cayley_radius ⟨I.lo,I.ab.le.trans I.hi⟩ (box x) x.property.1)

theorem peak_formula (q : I.R ≤ 1/3) {μ : Measure I.X} [IsProbabilityMeasure μ]
    (h : I.minimizing μ) : I.peak μ = I.threshold := by
  have a : 0 < cayley I.a := zero_lt_one.trans_le (cayley_one ⟨I.lo,I.ab.le.trans I.hi⟩)
  have b : 0 < cayley I.b := zero_lt_one.trans_le (cayley_one ⟨I.lo.trans I.ab.le,I.hi⟩)
  have m : cayley I.a/cayley I.b = Period.comp I.R := by
    rw [← inv_div,← cayley_radius ⟨I.lo,I.ab.le.trans I.hi⟩ ⟨I.lo.trans I.ab.le,I.hi⟩
      I.ab.le,cayley,inv_div]
    rfl
  have d := Period.dual I.pos
  have r : I.R < 1 := by linarith
  have j := Period.P_bounds (Period.comp_bounds I.pos r).1 (Period.comp_bounds I.pos r).2.le
  have u : 0 < Period.P 1 (Period.comp I.R) := by linarith [pi_pos]
  have g := I.invariant_value q
  rw [invariantPeak,I.shift_peak q h,show I.peak μ / cayley I.a * Period.comp I.R = I.peak μ / cayley I.b by rw [← m]; field_simp] at g
  rw [threshold,m,show 1-Period.comp I.R^2 = Period.cross I.R^2 by linarith,
    sqrt_sq (Period.cross_bounds I.pos r).1.le,Period.K_eq d,
    eq_div_iff (by positivity : 2*Period.P 1 (Period.comp I.R) ≠ 0)]
  field_simp at g
  linarith

#print axioms peak_formula
end
end Passive.Ellipse.Rim
