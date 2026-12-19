import Passive.OvalLog

namespace Passive.Ellipse
noncomputable section
open Real
variable {η s t v : ℝ}

def term (η s t v : ℝ) (j : ℕ) := monomial η s t v j / (1+η^j)
def regular (η s t v : ℝ) := ∑' j, term η s t v j

theorem term_bound (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) (j : ℕ) :
    ‖term η s t v j‖ ≤ 4*v*(1/15)^j := by
  rcases j.eq_zero_or_pos with rfl|q
  · simp [term,monomial]; positivity
  have l := a.lo
  have m : |P η s j * P η t j| ≤ 4*(1/15)^j := by
    rw [abs_mul]
    apply (mul_le_mul (bound a j) (bound b j) (abs_nonneg _) (by positivity)).trans
    rw [← sq,mul_pow,← pow_mul, Nat.mul_comm, pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (by positivity) (by norm_num)
  rw [Real.norm_eq_abs,term,monomial,abs_div,abs_div,abs_neg,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+η^j),abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),
    mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg p j)]
  apply (div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg l j))).trans
  apply (div_le_self (by positivity) (by exact_mod_cast q : (1:ℝ) ≤ j)).trans
  have e : v^j ≤ v := by
    simpa using pow_le_pow_of_le_one p h q
  exact (mul_le_mul e m (abs_nonneg _) p).trans_eq (by ring)

theorem total (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) :
    HasSum (term η s t v) (regular η s t v) :=
  (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/15) (by norm_num)).mul_left (4*v))
    (term_bound a b p h)).hasSum

theorem remainder (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) :
    |regular η s t v| ≤ 2/7*v := by
  have f := (hasSum_nat_add_iff' 1).mpr (total a b p h)
  have g := (hasSum_nat_add_iff' 1).mpr ((hasSum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/15) (by norm_num)).mul_left (4*v))
  have m := f.norm_le_of_bounded g (fun i => term_bound a b p h (i+1))
  rw [Finset.sum_range_one,show term η s t v 0 = 0 by simp [term,monomial],
    sub_zero,Real.norm_eq_abs,Finset.sum_range_one] at m
  exact m.trans_eq (by ring)

theorem functional (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) :
    regular η s t v + regular η s t (v*η) = log (block η s t v) := by
  have l := a.lo
  have f := (total a b p h).add (total a b (mul_nonneg p l)
    ((mul_le_of_le_one_left l h).trans (by linarith [a.hi])))
  refine f.unique ?_
  convert series_log a b p h using 1
  funext j
  have n : 0 < 1+η^j := by positivity
  unfold term monomial
  rw [mul_pow]
  field_simp
  ring

#print axioms total
#print axioms remainder
#print axioms functional
end
end Passive.Ellipse
