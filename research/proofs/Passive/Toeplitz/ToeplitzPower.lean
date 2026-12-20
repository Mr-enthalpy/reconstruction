import Passive.Toeplitz.ToeplitzLift

namespace Passive.Toeplitz
noncomputable section
open Real
variable {z a : ℂ} {n : ℕ}

theorem small_power (h : 8*n*‖a-1‖ ≤ 1) : ‖a^n-1‖ ≤ 1/4 := by
  have b (k : ℕ) (l : k ≤ n) : ‖a^k-1‖ ≤ 2*k*‖a-1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have p := ih (by omega)
      have m := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast (by omega : k ≤ n))
        (norm_nonneg (a-1))
      have t := norm_sub_norm_le (a^k) 1
      rw [norm_one] at t
      have w : ‖a^k‖ ≤ 2 := by linarith
      rw [show a^(k+1)-1 = a^k*(a-1)+(a^k-1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right w (norm_nonneg (a-1))]
  linarith [b n le_rfl]

theorem step_exp (v : ‖z‖ ≤ 1) :
    ‖(1+z)*Complex.exp (-z)-1‖ ≤ 3*‖z‖^2 := by
  have h : ‖-z‖ ≤ 1 := by simpa using v
  have a := Complex.norm_exp_sub_one_sub_id_le h
  have b := Complex.norm_exp_sub_one_le h
  rw [norm_neg] at a b
  rw [show (1+z)*Complex.exp (-z)-1 =
    (Complex.exp (-z)-1-(-z)) + z*(Complex.exp (-z)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left b (norm_nonneg z)]

theorem relative_exp (h : 24*‖z‖^2+1 ≤ (n:ℝ)) :
    ‖(1+z/n)^n*Complex.exp (-z)-1‖ ≤ 1/4 := by
  have p : 0 < (n:ℝ) := by nlinarith
  have q : (n:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have eq : ‖z/n‖ = ‖z‖/n := by simp
  have e : ‖z/n‖ ≤ 1 := by rw [eq,div_le_iff₀ p];nlinarith [sq_nonneg (‖z‖-1)]
  rw [show -z = (n:ℂ)*(-(z/n)) by rw [mul_neg,mul_div_cancel₀ _ q],
    Complex.exp_nat_mul,← mul_pow]
  apply small_power
  apply le_trans (mul_le_mul_of_nonneg_left (step_exp e) (by positivity))
  rw [eq,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  nlinarith [mul_le_mul_of_nonneg_left h p.le]

theorem abs_exp (h : 0 < (n:ℝ)) :
    ‖(1+z/n)^n‖ ≤ exp ‖z‖ := by
  rw [norm_pow]
  have e : ‖1+z/n‖ ≤ exp (‖z‖/n) := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_natCast,add_comm]
    exact add_one_le_exp _
  exact (pow_le_pow_left₀ (norm_nonneg _) e n).trans_eq (by
    rw [← exp_nat_mul,mul_div_cancel₀ _ h.ne'])

#print axioms relative_exp
#print axioms abs_exp
end
end Passive.Toeplitz
