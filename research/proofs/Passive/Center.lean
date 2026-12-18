import Passive.Codimension

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset Boundary

def basis (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | j+2 => X * basis v (j+1) - C v * basis v j

theorem basis_eval (v z : ℝ) (i : ℕ) : eval z (basis v i) = p v z (i+1) := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [basis,p]
  | more i a b =>
    rw [basis,eval_sub,eval_mul,eval_mul,eval_X,eval_C,a,b]
    rfl

theorem basis_degree (v : ℝ) (i : ℕ) :
    basis v i ≠ 0 ∧ (basis v i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [basis]
  | more i a b =>
    have top : (X * basis v (i+1)).natDegree = i+2 := by
      rw [natDegree_mul X_ne_zero b.1,natDegree_X,b.2]; omega
    have low := natDegree_C_mul_le v (basis v i)
    rw [a.2] at low
    have g : (basis v (i+2)).natDegree = i+2 := by
      rw [basis,natDegree_sub_eq_left_of_natDegree_lt (by omega),top]
    exact ⟨by intro t; simp [t] at g,g⟩

def cb (v : ℝ) (s : ℕ) := basis v (s/2) * basis v (s-s/2)

theorem cb_degree (v : ℝ) (s : ℕ) : (cb v s).natDegree = s := by
  rw [cb,natDegree_mul (basis_degree _ _).1 (basis_degree _ _).1,
    (basis_degree _ _).2,(basis_degree _ _).2]
  omega

def expandAt (v : ℝ) (a : ℕ → ℝ) (m : ℕ) := ∑ s ∈ range m, C (a s)*cb v s

theorem low (v : ℝ) (a : ℕ → ℝ) (m : ℕ) :
    (expandAt v a m).natDegree ≤ m-1 := by
  apply natDegree_sum_le_of_forall_le
  intro s h
  apply (natDegree_C_mul_le _ _).trans
  rw [cb_degree]
  have := mem_range.mp h
  omega

theorem no_cancel (v : ℝ) (a : ℕ → ℝ) (m : ℕ) (h : expandAt v a m = 0) :
    ∀ j < m, a j = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have eq : expandAt v a m + C (a m)*cb v m = 0 := by
      simpa only [expandAt,sum_range_succ] using h
    have z : a m = 0 := by
      by_contra b
      have g := eq_neg_of_add_eq_zero_left eq
      have d := low v a m
      cases m with
      | zero =>
        have q : cb v 0 = 1 := by simp [cb,basis]
        simp [expandAt,q,b] at eq
      | succ m =>
        rw [g,natDegree_neg,natDegree_C_mul b,cb_degree] at d
        omega
    have u := ih (by simpa [z] using eq)
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|g
    · exact z
    · exact u j g

theorem unmix {ι : Type} [Fintype ι] (z : ι → ℝ) (inj : Function.Injective z)
    (v : ℝ) (a : ℕ → ℝ) {m : ℕ} (cnt : m ≤ Fintype.card ι)
    (h : ∀ i, (∑ s ∈ range m, a s * center v (z i) s) = 0) : ∀ j < m, a j = 0 := by
  by_cases t : m = 0
  · simp [t]
  apply no_cancel v a m
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
  · intro i
    simpa only [expandAt,eval_finset_sum,eval_mul,eval_C,cb,basis_eval,center,atom] using h i
  · have := low v a m
    omega

#print axioms unmix
end
end Passive.MomentSplit.Jet
