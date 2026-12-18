import Passive.Products

/-! Costs of spreading the charges at fixed block counts. The identification
of the smoothed kernel with the Poisson average is an analytic input. -/
namespace Passive.Quantile
noncomputable section
open Finset Real

/-- d is the unsmoothed squared chord. Each angular displacement has
Poisson parameter r, so the difference has parameter r². -/
theorem chord {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    -log ((1-r^2)^2+r^2*d)/2 ≤ -log d/2 - log r := by
  have z := log_le_log (show 0 < r^2*d by positivity)
    (le_add_of_nonneg_left (sq_nonneg (1-r^2)))
  rw [log_mul (by positivity) hd.ne',log_pow] at z
  push_cast at z
  linarith

/-- f has zero diagonal. g includes self-interactions of the smeared charges. -/
theorem diagonal {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ι → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (zero : ∀ i ∈ s, f i i = 0)
    (diag : ∀ i ∈ s, g i i ≤ b)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j ≤ f i j + a) :
    (∑ i ∈ s, ∑ j ∈ s, g i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, f i j) + (s.card : ℝ)^2*a + s.card*b := by
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, g i j) ≤ (∑ j ∈ s, f i j) + s.card*a + b := by
    calc
      _ ≤ ∑ j ∈ s, (f i j + a + if j = i then b else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j = i
        · subst j
          rw [if_pos rfl,zero i hi]
          linarith [diag i hi]
        · rw [if_neg h,add_zero]
          exact off i hi j hj (Ne.symm h)
      _ = _ := by simp [sum_add_distrib,hi]
  refine (sum_le_sum row).trans (le_of_eq ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

/-- Independent draws within each block omit j and n-j diagonal pairs.
No inverse power of either block's mass is needed here. -/
theorem missing {x y z B : ℝ} (j k : ℕ) (hx : -B ≤ x) (hy : -B ≤ y) :
    (j:ℝ)*(j-1:ℝ)*x + 2*j*k*z + (k:ℝ)*(k-1:ℝ)*y ≤
      (j:ℝ)^2*x + 2*j*k*z + (k:ℝ)^2*y + ((j:ℝ)+k)*B := by
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k)]

#print axioms chord
#print axioms diagonal
#print axioms missing
end
end Passive.Quantile
