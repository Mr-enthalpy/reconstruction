import Passive.DiskPeak

namespace Passive.Ellipse.Spectrum
noncomputable section
open Charge MeasureTheory Set
variable (A : Spectrum) {q : ℝ}

theorem scaled (p : ∀ x, 0 ≤ 1+q*(A.density x-1)) :
    ∃ ν : ProbabilityMeasure Angle, ∀ j, cosMean ν (j+1) = q*A.val j ∧ sinMean ν (j+1) = 0 := by
  let D := fun x => 1+q*(A.density x-1)
  have c : Continuous D := by unfold D; fun_prop
  let ν := uniform.withDensity (fun x => ENNReal.ofReal (D x))
  have g (f : Angle → ℝ) (a : Continuous f) :
      (∫ x, f x ∂ν) = (∫ x, f x ∂uniform) +
        q*((∫ x, f x ∂A.law)-(∫ x, f x ∂uniform)) := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul c.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), A.integrate]
    have e (x) : ENNReal.toReal (ENNReal.ofReal (D x)) • f x =
        f x+q*(A.density x*f x-f x) := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ D x from p x),smul_eq_mul]
      unfold D; ring
    simp_rw [e]
    rw [integral_add (integ a) (integ (continuous_const.mul ((A.continuous.mul a).sub a))),
      integral_const_mul,integral_sub (integ (A.continuous.mul a)) (integ a)]
  have m := g (fun _ => 1) continuous_const
  simp [measureReal_def] at m
  have n : ν univ ≠ ⊤ := by intro h; simp [h] at m
  have i : IsProbabilityMeasure ν := by
    constructor
    rw [← ENNReal.ofReal_toReal n,m,ENNReal.ofReal_one]
  refine ⟨⟨ν,i⟩,fun j => ?_⟩
  change (∫ x, co (j+1) x ∂ν) = _ ∧ (∫ x, si (j+1) x ∂ν) = _
  rw [g _ (cco _),g _ (csi _),(A.moments j).1,(A.moments j).2,co_zero,si_zero]
  simp

end
end Passive.Ellipse.Spectrum

namespace Passive.Ellipse.Segment
noncomputable section
open Charge MeasureTheory
variable (I : Segment 0) (μ : Measure I.X) [IsProbabilityMeasure μ] {t : ℝ}

def halfLaw := I.balance μ (t := 1/2) (by norm_num) le_rfl

theorem half_val (j : ℕ) : (I.halfLaw μ).val j = -I.M μ (j+1) := by
  norm_num [halfLaw,balance]

theorem half_bound (x : Angle) :
    |(I.halfLaw μ).density x-1| ≤ I.rim.peak μ-1 := by
  rw [← Real.norm_eq_abs]
  apply ((I.halfLaw μ).sums x).norm_le_of_bounded (I.peak_sum μ)
  intro j
  rw [Spectrum.mode,I.half_val,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
    abs_of_nonneg (I.M_pos μ j),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left (co_le (j+1) x) (I.M_pos μ j)]

theorem disk_balance (l : 0 ≤ t) (u : t < 1) (h : t*I.rim.peak μ ≤ 1) :
    ∃ ν : ProbabilityMeasure Angle, ∀ j, (1-t)*cosMean ν (j+1)+t*I.M μ (j+1) = 0 ∧
      sinMean ν (j+1) = 0 := by
  have m := sub_pos.mpr u
  have p (x) : 0 ≤ 1+t/(1-t)*((I.halfLaw μ).density x-1) := by
    suffices -1 ≤ t/(1-t)*((I.halfLaw μ).density x-1) by linarith
    rw [div_mul_eq_mul_div,le_div_iff₀ m]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (I.half_bound μ x)).1 l]
  obtain ⟨ν,g⟩ := (I.halfLaw μ).scaled p
  refine ⟨ν,fun j => ⟨?_,(g j).2⟩⟩
  rw [(g j).1,I.half_val]
  field_simp
  ring

#print axioms disk_balance
end
end Passive.Ellipse.Segment
