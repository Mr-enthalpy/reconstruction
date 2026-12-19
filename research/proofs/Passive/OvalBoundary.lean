import Passive.OvalTransition

namespace Passive.Ellipse.Family
noncomputable section
open Set Threshold
variable (F : Family) {e : ℝ}

/-- The quadratic endpoint statistic. -/
def T := cubic F.a F.b

theorem test_bounds (p : 0 < e) :
    2*e-F.T ≤ F.test e ∧
    F.test e ≤ 2*e-F.T+(F.a*F.b)^2+7*e*F.T := by
  let a := F.a
  let b := F.b
  have lo : 0 ≤ a := F.lo
  have ab : a < b := F.ab
  have hi : b ≤ 1/4 := F.hi
  have j := lo.trans ab.le
  let u := a^4+a^3*b+a^2*b^2+a*b^3+b^4-(a*b)^2*(a^2+b^2)
  have k : 0 ≤ u := by
    unfold u
    linarith [pow_nonneg lo 4,pow_nonneg j 4,mul_nonneg (pow_nonneg lo 3) j,
      mul_nonneg lo (pow_nonneg j 3),mul_le_of_le_one_right (sq_nonneg (a*b))
        (show a^2+b^2 ≤ 1 by nlinarith)]
  have l : u ≤ 5*b^2 := by
    have m : b^4 ≤ b^2 := by nlinarith [sq_nonneg b,show b^2 ≤ 1 by nlinarith]
    unfold u
    linarith [mul_nonneg (sq_nonneg (a*b)) (show 0 ≤ a^2+b^2 by positivity),
      pow_le_pow_left₀ lo ab.le 4,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo ab.le 3) j,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo ab.le 2) (sq_nonneg b),
      mul_le_mul_of_nonneg_right ab.le (pow_nonneg j 3)]
  have eq : F.test e = 2*e-F.T+(a*b)^2+e*(2*a*b+u) := by
    rw [test,alpha,beta,F.tuned (left_mem_Icc.mpr zero_le_one)]
    unfold T W speed cubic fifth u a b
    simp only [tune]
    ring
  have v : 2*a*b+u ≤ 7*F.T := by
    change _ ≤ 7*(a^2+a*b+b^2)
    nlinarith
  rw [eq]
  constructor <;> linarith [mul_le_mul_of_nonneg_left v p.le,sq_nonneg (a*b),
    mul_nonneg p.le (show 0 ≤ 2*a*b+u by positivity)]

theorem boundary (p : 0 < e) (q : e ≤ 1/8192) :
    (F.T < 2*e-9605*e^2 → ∀ x ∈ Icc (0:ℝ) 1, F.curve e x < 0) ∧
    (2*e+9700*e^2 < F.T → ∃! x, F.Root e x) := by
  obtain ⟨l,r⟩ := F.test_bounds p
  obtain ⟨m,n⟩ := F.transition p q
  refine ⟨fun h => m (by linarith),fun h => n ?_⟩
  have z := mul_nonneg F.lo (F.lo.trans F.ab.le)
  have a : F.a*F.b ≤ F.T := by unfold T cubic; nlinarith
  have b : F.a*F.b ≤ 1/16 := by nlinarith [F.lo,F.hi,F.ab]
  have t := z.trans a
  rcases le_total F.T (6*e) with s|s
  · linarith [pow_le_pow_left₀ z (a.trans s) 2,mul_le_mul_of_nonneg_left s p.le,sq_nonneg e]
  · linarith [mul_le_mul a b z t,mul_le_mul_of_nonneg_right q t,
      mul_le_mul_of_nonneg_right q p.le]

#print axioms test_bounds
#print axioms boundary
end
end Passive.Ellipse.Family
