import Passive.OvalRoots

namespace Passive.Ellipse
noncomputable section
open Real
variable {η s t v : ℝ}

/-- Product over the four pairs of roots, with no choice of root order. -/
def block (η s t v : ℝ) :=
  (1-v^2*η^2)^2 - v*(1+v^2*η^2)*s*t + v^2*η*(s^2+t^2)

theorem product {a b c d : ℂ}
    (p : a+b = s) (q : a*b = η) (r : c+d = t) (h : c*d = η) (v : ℝ) :
    (block η s t v:ℂ) =
    (1-v*a*c)*(1-v*b*c)*(1-v*a*d)*(1-v*b*d) := by
  unfold block
  push_cast
  rw [← p,← r]
  have e := q.trans h.symm
  rw [← q]
  have f (x : ℂ) : (1-v*a*x)*(1-v*b*x) = 1-v*(a+b)*x+v^2*(a*b)*x^2 := by ring
  rw [mul_assoc ((1-(v:ℂ)*a*c)*(1-(v:ℂ)*b*c)),f,f]
  linear_combination (v^2*((a+b)^2-2*(a*b)) -
    v^3*(a*b)*(a+b)*(c+d)+v^4*(a*b)^2*(a*b+c*d))*e

theorem block_pos (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) :
    3/4 ≤ block η s t v := by
  have s0 := a.left
  have t0 := b.left
  have l := a.lo
  have m : v^2*η^2 ≤ 1/4096 := by
    rw [← mul_pow]
    have e : v*η ≤ 1/64 := (mul_le_of_le_one_left l h).trans a.hi
    nlinarith [mul_nonneg p l]
  have e : v*(1+v^2*η^2)*s*t ≤ 1/8 := by
    have c := mul_le_mul h (show 1+v^2*η^2 ≤ 3/2 by linarith) (by positivity) zero_le_one
    exact (mul_le_mul (mul_le_mul c a.right s0 (by norm_num)) b.right t0 (by norm_num)).trans
      (by norm_num)
  have f : 0 ≤ v^2*η*(s^2+t^2) := by positivity
  unfold block
  nlinarith [sq_nonneg (v^2*η^2)]

#print axioms product
#print axioms block_pos
end
end Passive.Ellipse
