import Passive.SweepOperator

namespace Passive.Sweep
noncomputable section
open MeasureTheory Real Set Arc Cosine

def angles : Measure Phase := Measure.comap Subtype.val law

theorem angle_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x, f x.val ∂angles) = ∫ x, f x ∂law := by
  rw [angles,integral_subtype_comap measurableSet_Icc]
  have e : law.restrict (Icc 0 π) = law := by
    rw [law,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_right.mpr Ioc_subset_Icc_self]
  rw [e]

instance : IsProbabilityMeasure angles := by
  have p := angle_integral (fun _ => (1:ℝ))
  simp [measureReal_def] at p
  have n : angles univ ≠ ⊤ := by intro h; simp [h] at p
  constructor
  rw [← ENNReal.ofReal_toReal n,p,ENNReal.ofReal_one]

theorem wave_mean (j : ℕ) :
    (∫ x, wave j x.val ∂angles) = if j = 0 then 1 else 0 := by
  rw [angle_integral,law_avg]
  simpa [wave] using mode (j:ℤ)

theorem wave_pair (i j : ℕ) :
    (∫ x, wave i x.val * wave j x.val ∂angles) =
    if i = j then (if i = 0 then 1 else 1/2) else 0 := by
  rw [angle_integral (fun x => wave i x * wave j x),law_avg]
  exact orthogonal i j

#print axioms angle_integral
#print axioms wave_pair
end
end Passive.Sweep
