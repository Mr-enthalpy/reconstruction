import Passive.DiskCamera
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Passive.DiskWindow
noncomputable section
open Real
variable {c : ℝ}

def phase (c x : ℝ) := arctan (c*sin x/(1+c*cos x))
def angle (c x : ℝ) := x-2*phase c x
def speed (c x : ℝ) := (1-c^2)/(1+c^2+2*c*cos x)
def unit (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem period (c x : ℝ) : angle c (x+2*π) = angle c x + 2*π := by
  rw [angle,angle,phase,phase,sin_add_two_pi,cos_add_two_pi]
  ring

theorem real_pos (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) : 0 < 1+c*cos x := by
  nlinarith [neg_one_le_cos x]

theorem derivative (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) :
    HasDerivAt (angle c) (speed c x) x := by
  have h := real_pos hc cu x
  have f := (((hasDerivAt_sin x).const_mul c).div
    (((hasDerivAt_cos x).const_mul c).const_add 1) h.ne').arctan
  have e := (hasDerivAt_id' x).sub (f.const_mul 2)
  have p : 0 < 1+c^2+2*c*cos x := by nlinarith [neg_one_le_cos x,sq_pos_of_ne_zero (show 1-c ≠ 0 by linarith)]
  convert e using 1
  simp only [speed,Pi.div_apply]
  have r : 0 < 1+(c*sin x/(1+c*cos x))^2 := by positivity
  rw [div_eq_iff p.ne']
  field_simp
  linear_combination (norm := ring) c^2*(2+2*c*cos x)*(sin_sq_add_cos_sq x)

theorem oriented (hc : 0 ≤ c) (cu : c < 1) {x y : ℝ} (h : x < y) :
    (1-c)/(1+c) ≤ (angle c y-angle c x)/(y-x) ∧
    (angle c y-angle c x)/(y-x) ≤ (1+c)/(1-c) := by
  obtain ⟨z,_,e⟩ := exists_hasDerivAt_eq_slope (angle c) (speed c) h
    (fun t _ => (derivative hc cu t).continuousAt.continuousWithinAt)
    (fun t _ => derivative hc cu t)
  rw [← e,speed]
  have l : (1-c)^2 ≤ 1+c^2+2*c*cos z := by nlinarith [neg_one_le_cos z]
  have u : 1+c^2+2*c*cos z ≤ (1+c)^2 := by nlinarith [cos_le_one z]
  have p := sub_pos.mpr cu
  have q : 0 < 1+c^2+2*c*cos z := (by positivity : 0 < (1-c)^2).trans_le l
  rw [div_le_div_iff₀ (by positivity) q,div_le_div_iff₀ q p]
  constructor
  · linarith [mul_le_mul_of_nonneg_left u p.le]
  · linarith [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 1+c)]

#print axioms period
#print axioms derivative
#print axioms oriented
end
end Passive.DiskWindow
