import Passive.OvalThree

namespace Passive.Ellipse
noncomputable section
open Real

/-- The final coordinate bounds the sum of the three coefficients and
the entire normalized remainder at this value of e. -/
def Expansion (e x a b c M : ℝ) :=
  ∃ d : ℝ, x = a+e*b+e^2*c+e^3*d ∧ |a|+|b|+|c|+|d| ≤ M

variable {e x a b c M y p q r N : ℝ}

theorem horner (lo : 0 ≤ e) (hi : e ≤ 1) (p q : ℝ) :
    |p+e*q| ≤ |p|+|q| :=
  (abs_add_le _ _).trans (add_le_add le_rfl (by
    rw [abs_mul,abs_of_nonneg lo]
    exact mul_le_of_le_one_left (abs_nonneg _) hi))

theorem Expansion.bound (h : Expansion e x a b c M) (lo : 0 ≤ e) (hi : e ≤ 1) :
    |x| ≤ M := by
  obtain ⟨d,rfl,f⟩ := h
  rw [show a+e*b+e^2*c+e^3*d = a+e*(b+e*(c+e*d)) by ring]
  linarith [horner lo hi a (b+e*(c+e*d)),horner lo hi b (c+e*d),horner lo hi c d]

theorem Expansion.mul (f : Expansion e x a b c M) (g : Expansion e y p q r N)
    (lo : 0 ≤ e) (hi : e ≤ 1) :
    Expansion e (x*y) (a*p) (a*q+b*p) (a*r+b*q+c*p) (M*N) := by
  obtain ⟨d,u,v⟩ := f
  obtain ⟨s,j,k⟩ := g
  let z := r+e*s
  let w := q+e*z
  have l : |z| ≤ |r|+|s| := horner lo hi r s
  have h : |w| ≤ |q|+|z| := horner lo hi q z
  have m : |y| ≤ |p|+|q|+|r|+|s| := by
    rw [show y = p+e*w by unfold w z; rw [j]; ring]
    linarith [horner lo hi p w]
  refine ⟨a*s+b*z+c*w+d*y,by unfold w z; rw [u,j]; ring,?_⟩
  have t := mul_le_mul v k (by positivity) (by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d])
  have bv := mul_le_mul_of_nonneg_left l (abs_nonneg b)
  have cv := mul_le_mul_of_nonneg_left (show |w| ≤ |q|+|r|+|s| by linarith) (abs_nonneg c)
  have dv := mul_le_mul_of_nonneg_left m (abs_nonneg d)
  apply le_trans (add_le_add (add_le_add (add_le_add le_rfl (abs_add_le _ _))
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)))
  simp only [abs_mul]
  linarith only [t,bv,cv,dv]

theorem const_exp (e : ℝ) (h : |x| ≤ M) : Expansion e x x 0 0 M :=
  ⟨0,by ring,by simpa⟩

theorem var_exp (e : ℝ) : Expansion e e 0 1 0 1 :=
  ⟨0,by ring,by norm_num⟩

theorem Expansion.add (f : Expansion e x a b c M) (g : Expansion e y p q r N) :
    Expansion e (x+y) (a+p) (b+q) (c+r) (M+N) := by
  obtain ⟨d,rfl,v⟩ := f
  obtain ⟨s,rfl,k⟩ := g
  exact ⟨d+s,by ring,by linarith [abs_add_le a p,abs_add_le b q,abs_add_le c r,abs_add_le d s]⟩

theorem Expansion.sub (f : Expansion e x a b c M) (g : Expansion e y p q r N) :
    Expansion e (x-y) (a-p) (b-q) (c-r) (M+N) := by
  obtain ⟨d,rfl,v⟩ := f
  obtain ⟨s,rfl,k⟩ := g
  exact ⟨d-s,by ring,by linarith [abs_sub a p,abs_sub b q,abs_sub c r,abs_sub d s]⟩

theorem Expansion.square (f : Expansion e x a b c M) (lo : 0 ≤ e) (hi : e ≤ 1) :
    Expansion e (x^2) (a*a) (a*b+b*a) (a*c+b*b+c*a) (M*M) := by
  rw [sq]
  exact f.mul f lo hi

theorem deviation (lo : 0 ≤ e) (f : Expansion e x a b c M) (g : Expansion e y a b c N) :
    |x-y| ≤ (M+N)*e^3 := by
  obtain ⟨d,rfl,v⟩ := f
  obtain ⟨s,rfl,k⟩ := g
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg lo _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg lo _)
  linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_sub d s]

#print axioms Expansion.mul
#print axioms deviation
end
end Passive.Ellipse
