import Passive.RayWeights

namespace Passive.Ray
noncomputable section
open Finset Polynomial
variable {n i : ℕ} {x h : ℂ}

def sample (x h : ℂ) (j : ℕ) := x + h*(j:ℂ)^2

theorem injective (x : ℂ) (p : h ≠ 0) : Function.Injective (sample x h) := by
  intro i j eq
  have v := mul_left_cancel₀ p (add_left_cancel eq)
  have e : i^2 = j^2 := by exact_mod_cast v
  nlinarith

theorem basis (p : h ≠ 0) (m : i ∈ Icc 1 n) :
    ‖(Lagrange.basis (Icc 1 n) (sample x h) i).eval x‖ ≤ 2 := by
  obtain ⟨a,b⟩ := mem_Icc.mp m
  rw [Lagrange.basis,eval_prod,norm_prod]
  apply le_of_eq_of_le _ (weights a b)
  refine prod_congr rfl ?_
  intro j _
  have e : sample x h i - sample x h j = h*↑((i:ℝ)^2-(j:ℝ)^2) := by
    unfold sample;push_cast;ring
  have f : x - sample x h j = -h*↑((j:ℝ)^2) := by unfold sample;push_cast;ring
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,e,f,norm_mul,norm_inv,
    norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (j:ℝ)),← div_eq_inv_mul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr p)

theorem extrapolate (p : h ≠ 0) {P : ℂ[X]} (d : P.natDegree < n) {M : ℝ}
    (s : ∀ j ∈ Icc 1 n, ‖P.eval (sample x h j)‖ ≤ M) :
    ‖P.eval x‖ ≤ n*(M*2) := by
  have g := Lagrange.eq_interpolate (s := Icc 1 n) (f := P) (injective x p).injOn
    (by rw [Nat.card_Icc,Nat.add_sub_cancel];exact degree_le_natDegree.trans_lt (by exact_mod_cast d))
  have e := congrArg (eval x) g
  simp only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C] at e
  rw [e]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ Icc 1 n, M*2)
  · apply sum_le_sum
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (s j hj) (basis p hj) (norm_nonneg _) ((norm_nonneg _).trans (s j hj))
  · simp [Nat.card_Icc]

def denom (a : Fin n → ℂ) (z : ℂ) := ∏ i, (z-a i)
def kernel (a c : Fin n → ℂ) (z : ℂ) := ∑ i, c i / (z-a i)
def numerator (a c : Fin n → ℂ) : ℂ[X] :=
  ∑ i, C (c i) * ∏ j ∈ univ.erase i, (X - C (a j))

theorem degree (a c : Fin n → ℂ) (hn : 0 < n) : (numerator a c).natDegree < n := by
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simp [card_erase_of_mem]

theorem evaluate (a c : Fin n → ℂ) (z : ℂ) (hz : ∀ i, z ≠ a i) :
    (numerator a c).eval z = kernel a c z * denom a z := by
  simp only [numerator,kernel,eval_finset_sum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [denom,← mul_prod_erase _ _ (mem_univ i),← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (hz i))]

#print axioms extrapolate
end
end Passive.Ray
