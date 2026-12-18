import Passive.DiskAngle

namespace Passive.DiskWindow
noncomputable section
open Real
variable {c : ℝ}

theorem unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  rw [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem trig (x : ℝ) : unit x = cos x + sin x * Complex.I := by
  rw [unit,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem phase_pair (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) :
    unit (-phase c x) * (1+c*unit x) = unit (phase c x) * (1+c*unit (-x)) := by
  have eq : sin (phase c x) * (1+c*cos x) = cos (phase c x) * (c*sin x) := by
    rw [phase,sin_arctan,cos_arctan,div_mul_eq_mul_div,
      div_mul_cancel₀ _ (real_pos hc cu x).ne']
    ring
  have h := congrArg Complex.ofReal eq
  push_cast at h
  simp only [trig,cos_neg,sin_neg,Complex.ofReal_neg,Complex.ofReal_sin,Complex.ofReal_cos]
  linear_combination -2*Complex.I*h

theorem lift (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) :
    F c (unit x) = unit (angle c x) := by
  have h : ‖unit x‖ = 1 := by simp [unit,Complex.norm_exp]
  have p := denom (c := c) (by rwa [abs_of_nonneg hc]) h
  rw [F,div_eq_iff p]
  apply mul_left_cancel₀ (show unit (phase c x) ≠ 0 from Complex.exp_ne_zero _)
  have e : unit (phase c x) * unit (angle c x) = unit x * unit (-phase c x) := by
    rw [← unit_add,← unit_add,angle]
    congr 1
    ring
  have q : unit x * unit (-x) = 1 := by rw [← unit_add,add_neg_cancel]; simp [unit]
  rw [← mul_assoc _ (unit (angle c x)),e,mul_assoc,phase_pair hc cu]
  linear_combination -unit (phase c x)*c*q

#print axioms lift
end
end Passive.DiskWindow
