import Passive.SweepPhase

namespace Passive.Sweep
noncomputable section
open MeasureTheory Real Cosine
variable {r : ℂ}

def phase (x : ℝ) := Complex.exp (x*Complex.I)
def den (r : ℂ) (x : ℝ) := 1-2*r*cos x+r^2
def series (r : ℂ) (x : ℝ) := ((1-r^2)/den r x).re

theorem circle_pair (x : ℝ) :
    phase x + phase (-x) = 2*(cos x:ℂ) ∧ phase x * phase (-x) = 1 := by
  simp only [phase,Complex.ofReal_cos,Complex.ofReal_neg,Complex.two_cos,← Complex.exp_add]
  simp [neg_mul]

theorem pair_pow (x : ℝ) (j : ℕ) :
    (r*phase x)^j + (r*phase (-x))^j = r^j * (2*(wave j x:ℂ)) := by
  have e (x : ℝ) : phase x ^ j = phase (j*x) := by
    rw [phase,phase,← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  rw [mul_pow,mul_pow,← mul_add,e,e,mul_neg]
  rw [show wave j x = cos (j*x) from rfl,(circle_pair _).1]

theorem nonzero (hr : ‖r‖ < 1) (x : ℝ) : 1-r*phase x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have p := congrArg norm e
  rw [norm_one,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one] at p
  exact hr.ne p.symm

theorem factor (r : ℂ) (x : ℝ) :
    den r x = (1-r*phase x)*(1-r*phase (-x)) := by
  unfold den
  linear_combination r*(circle_pair x).1 - r^2*(circle_pair x).2

theorem sum (hr : ‖r‖ < 1) (x : ℝ) :
    HasSum (fun j => 2*(r^j).re*wave j x) (series r x+1) := by
  have g (t : ℝ) : ‖r*phase t‖ < 1 := by
    rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr
  have h := (hasSum_geometric_of_norm_lt_one (g x)).add
    (hasSum_geometric_of_norm_lt_one (g (-x)))
  have e : (1-r*phase x)⁻¹ + (1-r*phase (-x))⁻¹ = (1-r^2)/den r x + 1 := by
    rw [factor]
    have a := nonzero hr x
    have b := nonzero hr (-x)
    field_simp
    linear_combination -r^2*(circle_pair x).2
  rw [e] at h
  have l := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.one_re] at l
  unfold series
  convert l using 1
  funext j
  rw [← Complex.add_re,pair_pow]
  simp [Complex.mul_re]
  ring

#print axioms sum
end
end Passive.Sweep
