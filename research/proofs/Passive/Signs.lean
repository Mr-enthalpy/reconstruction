import Passive.DirectJet

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial

theorem alternates (l : List ℝ) (p : ∀ v ∈ l, 0 < v) (i : ℕ) (b : i ≤ l.length) :
    0 < (-1:ℝ)^(l.length+i)*(poly l).coeff i := by
  induction l generalizing i with
  | nil =>
    have : i = 0 := by simpa using b
    simp [this,poly]
  | cons v l ih =>
    have u := p v (by simp)
    have f := ih (fun y h => p y (by simp [h]))
    simp only [List.length_cons] at b ⊢
    rw [poly,sub_mul,coeff_sub,coeff_C_mul]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,add_zero,pow_succ]
      have r := f 0 (Nat.zero_le _)
      rw [add_zero] at r
      linarith only [mul_pos u r]
    | succ j =>
      rw [coeff_X_mul,show l.length+1+(j+1) = l.length+j+2 by omega,pow_add]
      have g : 0 ≤ (-1:ℝ)^(l.length+(j+1)) * (poly l).coeff (j+1) := by
        by_cases t : j+1 ≤ l.length
        · exact (f _ t).le
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [size];omega),mul_zero]
      rw [← Nat.add_assoc,pow_succ] at g
      linarith only [f j (by omega),mul_nonneg u.le g]

theorem poly_append (l k : List ℝ) : poly (l++k) = poly l * poly k := by
  induction l with
  | nil => simp [poly]
  | cons v l ih => simp [poly,ih,mul_assoc]

theorem active (l : List ℝ) (p : ∀ v ∈ l, 0 < v) (i : ℕ) (b : i ≤ 2*l.length+1) :
    (X*(1-X)*poly l^2).coeff (i+1) ≠ 0 := by
  have q := alternates (1::(l++l)) (by
    intro y hy
    simp at hy
    rcases hy with rfl|h
    · norm_num
    · exact p _ h) i (by simp;omega)
  have g : (poly (1::(l++l))).coeff i ≠ 0 := by
    intro h
    rw [h,mul_zero] at q
    exact lt_irrefl _ q
  rw [show X*(1-X)*poly l^2 = X*(-poly (1::(l++l))) by
    rw [poly,poly_append,map_one]; ring,coeff_X_mul,coeff_neg]
  exact neg_ne_zero.mpr g

#print axioms active
end
end Passive.MomentSplit.Jet
