import Passive.OvalDensity
import Passive.OvalModes

namespace Passive.Ellipse.Spectrum
noncomputable section
open Charge MeasureTheory Set
variable (A : Spectrum)

theorem mass : (∫ x, A.density x ∂uniform) = 1 := by
  have h := A.test (f := fun _ => 1) continuous_const (by simp)
  simp only [mul_one,integral_const_mul,co_zero,mul_zero,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  exact sub_eq_zero.mp (h.unique hasSum_zero)

def law := uniform.withDensity (fun x => ENNReal.ofReal (A.density x))

theorem integrate (f : Angle → ℝ) :
    (∫ x, f x ∂A.law) = ∫ x, A.density x*f x ∂uniform := by
  have pos (x) : 0 ≤ A.density x := (by norm_num : (0:ℝ) ≤ 1/10).trans (A.density_range x).1
  rw [law,integral_withDensity_eq_integral_toReal_smul A.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _),smul_eq_mul]

instance : IsProbabilityMeasure A.law := by
  have e := A.integrate (fun _ => 1)
  simp [measureReal_def,A.mass] at e
  have n : A.law univ ≠ ⊤ := by intro h; simp [h] at e
  constructor
  rw [← ENNReal.ofReal_toReal n,e,ENNReal.ofReal_one]

theorem moments (k : ℕ) :
    (∫ x, co (k+1) x ∂A.law) = A.val k ∧ (∫ x, si (k+1) x ∂A.law) = 0 := by
  rw [A.integrate,A.integrate]
  have r := A.test (cco (k+1)) (co_le _)
  have i := A.test (csi (k+1)) (si_le _)
  simp_rw [real_pair,co_zero,sub_zero,Nat.succ.injEq] at r
  simp_rw [imag_pair,si_zero,sub_zero,mul_zero] at i
  have j (n : ℕ) : A.val n * (if n=k then 1 else 0) = if n=k then A.val k else 0 := by
    by_cases h : n=k <;> simp [h]
  simp_rw [j] at r
  exact ⟨r.unique (hasSum_ite_eq k _),i.unique hasSum_zero⟩

#print axioms mass
#print axioms moments
end
end Passive.Ellipse.Spectrum
