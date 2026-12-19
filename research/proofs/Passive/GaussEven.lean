import Passive.GaussPeriod

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b : ℝ}

theorem whole (ha : 0 < a) (hb : 0 < b) :
    (∫ x, weight a b x) = 2 * P a b := by
  have img : (fun x : ℝ => -x) '' Ioi 0 = Iio 0 := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact neg_neg_of_pos (show 0 < y from hy),
      fun h => ⟨-x,neg_pos.mpr (show x < 0 from h),neg_neg _⟩⟩
  have d (x : ℝ) (_h : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y => -y) (-1) (Ioi (0:ℝ)) x :=
    (hasDerivAt_id' x).neg.hasDerivWithinAt
  have g := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d
    (fun _ _ _ _ h => neg_injective h) (weight a b)
  rw [img] at g
  have e : (∫ x in Iio (0:ℝ), weight a b x) = P a b := by
    simpa [weight,P] using g
  rw [← integral_add_compl measurableSet_Ioi (finite ha hb),compl_Ioi,
    integral_Iic_eq_integral_Iio,e,two_mul]
  rfl

theorem diag (ha : 0 < a) : P a a = a⁻¹*(π/2) := by
  have h : P 1 1 = π/2 := by
    have eq (x : ℝ) : weight 1 1 x = (1+x^2)⁻¹ := by
      rw [weight,← sq,sqrt_sq (by positivity),one_pow,add_comm]
    simp [P,eq]
  simpa [h] using P_scale ha 1 1

#print axioms whole
#print axioms diag
end
end Passive.Period
