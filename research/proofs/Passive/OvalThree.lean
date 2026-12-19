import Passive.OvalKernel

namespace Passive.Ellipse
noncomputable section
open Real
variable {η s t : ℝ}

def approx (η s t : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (-1:ℝ)^j * log (block η s t (η^j))

theorem error_eq (a : Range η s) (b : Range η t) (n : ℕ) :
    regular η s t 1 - approx η s t n = (-1:ℝ)^n * regular η s t (η^n) := by
  have l := a.lo
  have u : η ≤ 1 := by linarith [a.hi]
  induction n with
  | zero => simp [approx]
  | succ n e =>
    have f := functional a b (pow_nonneg l n) (pow_le_one₀ l u)
    rw [approx,Finset.sum_range_succ,← sub_sub,← approx,e,pow_succ,pow_succ,← f]
    ring

theorem error (a : Range η s) (b : Range η t) (n : ℕ) :
    |regular η s t 1 - approx η s t n| ≤ 2/7*η^n := by
  rw [error_eq a b,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact remainder a b (pow_nonneg a.lo n) (pow_le_one₀ a.lo (by linarith [a.hi]))

def ratio (η s t : ℝ) := block η s t 1 * block η s t (η^2) / block η s t η

theorem three (a : Range η s) (b : Range η t) :
    |regular η s t 1 - log (ratio η s t)| ≤ 2/7*η^3 := by
  have l := a.lo
  have u : η ≤ 1 := by linarith [a.hi]
  have p (v : ℝ) (q : 0 ≤ v) (h : v ≤ 1) : 0 < block η s t v :=
    lt_of_lt_of_le (by norm_num) (block_pos a b q h)
  have m := p 1 zero_le_one le_rfl
  have k := p (η^2) (sq_nonneg _) (pow_le_one₀ l u)
  have h := p η l u
  have e : approx η s t 3 = log (ratio η s t) := by
    rw [ratio,log_div (mul_pos m k).ne' h.ne',log_mul m.ne' k.ne',approx]
    norm_num [Finset.sum_range_succ]
    ring
  rw [← e]
  exact error a b 3

#print axioms error_eq
#print axioms error
#print axioms three
end
end Passive.Ellipse
