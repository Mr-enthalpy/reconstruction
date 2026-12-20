import Passive.Toeplitz.ToeplitzSpin

namespace Passive.Toeplitz
noncomputable section
open Finset Arc Real
variable {d N : ℕ} {t : ℝ}

theorem half_turn (p : π ≤ (d:ℝ)) :
    ∃ t : ℝ, unitCircle t^d = -1 ∧ ‖unitCircle t-1‖ ≤ 2*π/d := by
  have dp := pi_pos.trans_le p
  have nz : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  let t : ℝ := π/(2*d)
  have e : unitCircle t = Complex.exp (π/d*Complex.I) := by
    unfold unitCircle t
    push_cast
    congr 1
    field_simp
  refine ⟨t,?_,?_⟩
  · rw [e,← Complex.exp_nat_mul,show (d:ℂ)*(π/d*Complex.I) = π*Complex.I by field_simp,
      Complex.exp_pi_mul_I]
  have k : ‖(π:ℂ)/d*Complex.I‖ = π/d := by
    rw [norm_mul,norm_div,Complex.norm_I,mul_one,Complex.norm_natCast,Complex.norm_of_nonneg pi_pos.le]
  rw [e]
  apply (Complex.norm_exp_sub_one_le (by rw [k];exact (div_le_one dp).mpr p)).trans
  rw [k,mul_div_assoc]

theorem chord (t : ℝ) (j : ℕ) :
    ‖unitCircle t^j-1‖ ≤ j*‖unitCircle t-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show unitCircle t^j*unitCircle t-1 =
      (unitCircle t^j-1)*unitCircle t + (unitCircle t-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,unit_norm,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_right ih _

theorem clip (x v : Ray.Space d) (S : Fin d → Prop) [DecidablePred S] {c : ℝ}
    (p : 0 ≤ c) (h : ∀ i, S i → ‖v i‖ ≤ c*‖x i‖) :
    ∃ y : Ray.Space d, (∀ i, S i → y i = 0) ∧ ‖v-y‖ ≤ c*‖x‖ := by
  let y : Ray.Space d := WithLp.toLp 2 fun i => if S i then 0 else v i
  refine ⟨y,fun i hi => if_pos hi,?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases b : S i
  · simpa [y,b] using h i b
  simp [y,b,mul_nonneg p]

theorem cut_left (x : Ray.Space d) (u : unitCircle t^d = -1) (N : ℕ) :
    ∃ y : Ray.Space d, (∀ i : Fin d, d-N ≤ i.val → y i = 0) ∧
      ‖x+spin t x-y‖ ≤ N*‖unitCircle t-1‖*‖x‖ := by
  apply clip _ _ (fun i => d-N ≤ i.val) (by positivity)
  intro i h
  change ‖x i+unitCircle t^i.val*x i‖ ≤ _
  have l : ((d-i.val:ℕ):ℝ) ≤ N := by exact_mod_cast (by omega : d-i.val ≤ N)
  have e : unitCircle t^i.val*(unitCircle t^(d-i.val)-1) = -(1+unitCircle t^i.val) := by
    rw [mul_sub,← pow_add,Nat.add_sub_of_le i.isLt.le,u];ring
  rw [← one_add_mul, norm_mul,← norm_neg (1+_),← e,norm_mul,norm_pow,unit_norm,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_right ((chord _ _).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))) (norm_nonneg _)

theorem cut_right (x : Ray.Space d) (t : ℝ) (N : ℕ) :
    ∃ y : Ray.Space d, (∀ i : Fin d, i.val < N → y i = 0) ∧
      ‖x-spin t x-y‖ ≤ N*‖unitCircle t-1‖*‖x‖ := by
  apply clip _ _ (fun i => i.val < N) (by positivity)
  intro i h
  change ‖x i-unitCircle t^i.val*x i‖ ≤ _
  have l : (i.val:ℝ) ≤ N := by exact_mod_cast h.le
  rw [norm_sub_rev,← sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((chord _ _).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))) (norm_nonneg _)

#print axioms half_turn
#print axioms cut_left
#print axioms cut_right
end
end Passive.Toeplitz
