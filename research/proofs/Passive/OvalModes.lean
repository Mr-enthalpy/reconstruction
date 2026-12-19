import Passive.OvalAverage

namespace Passive.Ellipse
noncomputable section
open Charge MeasureTheory
open scoped ComplexConjugate

theorem plain (j : ℕ) : (∫ x, w x^j ∂uniform) = if j=0 then 1 else 0 := by
  simpa using ortho j 0

theorem mode_pair (j k : ℕ) :
    (∫ x, ((2*co (j+1) x : ℝ):ℂ)* w x^k ∂uniform) = if j+1=k then 1 else 0 := by
  have e (x) : ((2*co (j+1) x : ℝ):ℂ)* w x^k =
      w x^(k+(j+1)) + w x^k * conj (w x^(j+1)) := by
    rw [co,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_eq_add_conj,pow_add]
    ring
  simp_rw [e]
  rw [integral_add (integ (by fun_prop)) (integ (by fun_prop)),plain,ortho,
    if_neg (by omega : k+(j+1) ≠ 0),zero_add]
  split_ifs <;> first | rfl | omega

theorem real_pair (j k : ℕ) :
    (∫ x, 2*co (j+1) x*co k x ∂uniform) = if j+1=k then 1 else 0 := by
  have h := integral_re (μ := uniform) (integ (by fun_prop :
    Continuous fun x => ((2*co (j+1) x : ℝ):ℂ)* w x^k))
  rw [mode_pair] at h
  change (∫ x, (((2*co (j+1) x : ℝ):ℂ)*w x^k).re ∂uniform) =
    (if j+1=k then (1:ℂ) else 0).re at h
  simpa [co,apply_ite Complex.re] using h

theorem imag_pair (j k : ℕ) :
    (∫ x, 2*co (j+1) x*si k x ∂uniform) = 0 := by
  have h := integral_im (μ := uniform) (integ (by fun_prop :
    Continuous fun x => ((2*co (j+1) x : ℝ):ℂ)* w x^k))
  rw [mode_pair] at h
  change (∫ x, (((2*co (j+1) x : ℝ):ℂ)*w x^k).im ∂uniform) =
    (if j+1=k then (1:ℂ) else 0).im at h
  simpa [si,apply_ite Complex.im] using h

theorem co_zero (k : ℕ) : (∫ x, co (k+1) x ∂uniform) = 0 := by
  have h := integral_re (μ := uniform) (integ (by fun_prop :
    Continuous fun x => w x^(k+1)))
  change (∫ x, (_ : ℂ).re ∂uniform) = (_ : ℂ).re at h
  simpa [plain,co] using h

theorem si_zero (k : ℕ) : (∫ x, si (k+1) x ∂uniform) = 0 := by
  have h := integral_im (μ := uniform) (integ (by fun_prop :
    Continuous fun x => w x^(k+1)))
  change (∫ x, (_ : ℂ).im ∂uniform) = (_ : ℂ).im at h
  simpa [plain,si] using h

#print axioms real_pair
#print axioms imag_pair
end
end Passive.Ellipse
