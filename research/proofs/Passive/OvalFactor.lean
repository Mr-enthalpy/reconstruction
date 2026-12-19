import Passive.OvalFlow

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
variable {e l x y h : ℝ}

def factor (e l x y h : ℝ) := 1+e*h-e^2*first l x*first l y

theorem log_factor (p : Small e) (g : Gain l) (a : Site x) (b : Site y) (k : |h| ≤ 4) :
    1/2 ≤ factor e l x y h ∧
    e*h-51*e^2 ≤ log (factor e l x y h) ∧ log (factor e l x y h) ≤ e*h+e^2 := by
  let z := factor e l x y h
  have m : |e^2*first l x*first l y| ≤ e^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) (unit g b)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (unit g a))
  have r := abs_le.mp m
  have d : |z-1| ≤ 5*|e| := by
    have j : |e*h| ≤ |e| * 4 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
    have t : e^2 ≤ |e| := by
      nlinarith [show |e| ≤ 1/64 from p,sq_abs e,abs_nonneg e]
    unfold z factor
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2]
  have lo : 1/2 ≤ z := by linarith [(abs_le.mp d).1,show |e| ≤ 1/64 from p]
  have pos : 0 < z := by linarith
  have z0 : |z-1-e*h| ≤ e^2 := by
    rw [show z-1-e*h = -(e^2*first l x*first l y) by unfold z factor; ring,abs_neg]
    exact m
  have j := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at j
  have s : z⁻¹-1 ≤ -(z-1)+50*e^2 := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ pos]
    have t := pow_le_pow_left₀ (abs_nonneg _) d 2
    rw [sq_abs,mul_pow,sq_abs] at t
    linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg e)]
  change 1/2 ≤ z ∧ e*h-51*e^2 ≤ log z ∧ log z ≤ e*h+e^2
  exact ⟨lo,by linarith [(abs_le.mp z0).1],
    by linarith [(abs_le.mp z0).2,log_le_sub_one_of_pos pos]⟩

#print axioms log_factor
end
end Passive.Ellipse.Flow
