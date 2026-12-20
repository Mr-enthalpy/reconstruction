import Passive.RayPolynomial

/-! Transfer of a Cauchy sum across the physical boundary at polynomial cost. -/
namespace Passive.Ray
noncomputable section
open Finset Real
variable {n : ℕ} {x h : ℂ} {M : ℝ}

theorem sample_dist (j : ℕ) (x h : ℂ) :
    ‖sample x h j - x‖ = ‖h‖*(j:ℝ)^2 := by
  simp [sample,norm_pow]

theorem denominator (a : Fin n → ℂ) (hn : 0 < n) {y : ℂ}
    (r : ∀ i, n*‖y-x‖ ≤ ‖x-a i‖) :
    ‖denom a y‖ ≤ exp 1 * ‖denom a x‖ := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (∏ _i : Fin n, exp (1/n)) = exp 1 := by
    rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_one_div_cancel p.ne']
  rw [denom,denom,norm_prod,norm_prod,← e,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i _
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(n:ℝ))) (norm_nonneg (x-a i))
  have t : ‖y-x‖ ≤ ‖x-a i‖/n := (le_div_iff₀ p).mpr (by rw [mul_comm];exact r i)
  rw [add_mul,one_mul,one_div,← div_eq_inv_mul] at b
  rw [one_div]
  have o := norm_add_le (y-x) (x-a i)
  rw [sub_add_sub_cancel] at o
  linarith

theorem relative (a c : Fin n → ℂ) (hn : 0 < n) (p : h ≠ 0) (m : 0 ≤ M)
    (r : ∀ i, ‖h‖*(n:ℝ)^3 < ‖x-a i‖)
    (s : ∀ j ∈ Icc 1 n, ‖kernel a c (sample x h j)‖ ≤ M) :
    ‖kernel a c x‖ ≤ 2*n*exp 1*M := by
  have q : ∀ i, x ≠ a i := fun i =>
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) (r i)))
  have u : 0 < ‖denom a x‖ := norm_pos_iff.mpr
    (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (q i))
  have w : ∀ j ∈ Icc 1 n, ‖(numerator a c).eval (sample x h j)‖ ≤ M*(exp 1*‖denom a x‖) := by
    intro j hj
    have t (i : Fin n) : n*‖sample x h j-x‖ < ‖x-a i‖ := by
      rw [sample_dist]
      apply lt_of_le_of_lt _ (r i)
      have b : (j:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
      have v := pow_le_pow_left₀ (by positivity) b 2
      linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ n*‖h‖)]
    have z : ∀ i, sample x h j ≠ a i := by
      intro i e
      have k := t i
      rw [e,norm_sub_rev (a i) x] at k
      exact k.not_ge (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn))
    rw [evaluate a c _ z,norm_mul]
    exact mul_le_mul (s j hj) (denominator a hn (fun i => (t i).le)) (norm_nonneg _) m
  have e := extrapolate p (degree a c hn) w
  rw [evaluate a c _ q,norm_mul] at e
  apply le_of_mul_le_mul_right _ u
  linarith

#print axioms relative
end
end Passive.Ray
