import Passive.OvalBlockJet

namespace Passive.Ellipse
noncomputable section
variable {e s t : ℝ}

def move (e t : ℝ) := t-e*t^3+e^2*(2*t+t^5)
def cubic (s t : ℝ) := s^2+s*t+t^2
def fifth (s t : ℝ) := s^4+s^3*t+s^2*t^2+s*t^3+t^4
def slope (e s t : ℝ) := 1-e*cubic s t+e^2*(2+fifth s t)

theorem diff (e s t : ℝ) : move e s - move e t = (s-t)*slope e s t := by
  unfold move slope cubic fifth
  ring

theorem unit_pow (a : Range e s) (n : ℕ) : s^n ≤ 1 :=
  pow_le_one₀ a.left (by linarith [a.right])

theorem cubic_le (a : Range e s) (b : Range e t) : cubic s t ≤ 3 := by
  unfold cubic
  linarith [unit_pow a 2,unit_pow b 2,sq_nonneg (s-t)]

theorem fifth_le (a : Range e s) (b : Range e t) : fifth s t ≤ 5 := by
  have h (i j : ℕ) : s^i*t^j ≤ 1 := (mul_le_of_le_one_right
    (pow_nonneg a.left i) (unit_pow b j)).trans (unit_pow a i)
  unfold fifth
  have m := h 3 1
  have n := h 1 3
  rw [pow_one] at m n
  linarith [unit_pow a 4,unit_pow b 4,h 2 2]

theorem slope_pos (a : Range e s) (b : Range e t) : 1/2 ≤ slope e s t := by
  have h := a.left
  have g := b.left
  have m : 0 ≤ fifth s t := by unfold fifth; positivity
  unfold slope
  linarith [mul_le_mul_of_nonneg_left (cubic_le a b) a.lo,a.hi,
    mul_nonneg (sq_nonneg e) (show 0 ≤ 2+fifth s t by linarith)]

theorem move_range (a : Range e s) : 0 ≤ move e s ∧ move e s ≤ 1/2 := by
  have b : Range e 0 := ⟨a.lo,a.hi,le_rfl,by norm_num⟩
  have l := mul_nonneg a.left ((by norm_num : (0:ℝ) ≤ 1/2).trans (slope_pos a b))
  have m := diff e s 0
  simp [show move e 0 = 0 by simp [move]] at m
  refine ⟨l.trans m.ge,?_⟩
  unfold move
  have h := mul_nonneg a.lo (pow_nonneg a.left 3)
  have j := mul_le_mul_of_nonneg_left (unit_pow a 5) (sq_nonneg e)
  have k := mul_le_mul_of_nonneg_left a.right (sq_nonneg e)
  nlinarith [a.right,a.lo,a.hi]

theorem move_exp (a : Range e s) :
    Expansion e (move e s) s (-(s^3)) (2*s+s^5) 5 := by
  have l := a.left
  refine ⟨0,by unfold move; ring,?_⟩
  rw [abs_of_nonneg l,abs_neg,abs_of_nonneg (pow_nonneg l 3),
    abs_of_nonneg (by positivity : 0 ≤ 2*s+s^5),abs_zero]
  linarith [unit_pow a 3,unit_pow a 5,a.right]

theorem slope_exp (a : Range e s) (b : Range e t) :
    Expansion e (slope e s t) 1 (-cubic s t) (2+fifth s t) 11 := by
  have l := a.left
  have m := b.left
  refine ⟨0,by unfold slope; ring,?_⟩
  rw [abs_one,abs_neg,abs_of_nonneg (by unfold cubic; positivity : 0 ≤ cubic s t),
    abs_of_nonneg (by unfold fifth; positivity : 0 ≤ 2+fifth s t),abs_zero]
  linarith [cubic_le a b,fifth_le a b]

#print axioms diff
#print axioms slope_pos
#print axioms move_range
end
end Passive.Ellipse
