import Passive.ShiftLaw

/-! Chebyshev modes in the signed pixel variable. The coefficients of
T_j(A+B X) and of its forward difference are nonnegative for A ≥ 1, B ≥ 0. -/
namespace Passive.Exterior
noncomputable section
open Real Polynomial Finset Arc Cosine
variable {a b u A B : ℝ}

def T (A B : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C A + C B * X
  | j+2 => (C (2*A) + C (2*B) * X) * T A B (j+1) - T A B j

theorem deg (A B : ℝ) (j : ℕ) : (T A B j).natDegree ≤ j := by
  have h (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [T]
    | 1 => exact h _ _
    | j+2 =>
      rw [T]
      exact (natDegree_sub_le ..).trans (max_le
        (natDegree_mul_le.trans ((Nat.add_le_add (h _ _) (ih (j+1) (by omega))).trans
          (by omega))) ((ih j (by omega)).trans (by omega)))

theorem positive (hA : 1 ≤ A) (hB : 0 ≤ B) (j i : ℕ) :
    0 ≤ (T A B j).coeff i ∧ (T A B j).coeff i ≤ (T A B (j+1)).coeff i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simpa [T] using hA
    | succ i =>
      simp only [T,coeff_one,coeff_add,coeff_C,coeff_C_mul,coeff_X]
      split_ifs <;> first | contradiction | omega | simp [hB]
  | succ j ih =>
    have hi := ih i
    refine ⟨hi.1.trans hi.2,?_⟩
    rw [show T A B (j+2) = (C (2*A)+C (2*B)*X)*T A B (j+1)-T A B j from rfl,add_mul,mul_assoc,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul]
    have pos : 0 ≤ (X * T A B (j+1)).coeff i := by
      cases i with
      | zero => simp
      | succ r => rw [coeff_X_mul]; exact (ih r).1.trans (ih r).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (hi.1.trans hi.2),mul_nonneg hB pos]

theorem trig {z θ : ℝ} (h : A + B*z = cos θ) (j : ℕ) :
    (T A B j).eval z = wave j θ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [T,wave]
    | 1 => simpa [T,wave] using h
    | j+2 =>
      rw [T,eval_sub,eval_mul,ih (j+1) (by omega),ih j (by omega)]
      simp only [eval_add,eval_mul,eval_C,eval_X,wave]
      push_cast
      rw [show 2*A+2*B*z = 2*cos θ by linarith,
        show ((j:ℝ)+2)*θ = ((j:ℝ)+1)*θ+θ by ring,
        show (j:ℝ)*θ = ((j:ℝ)+1)*θ-θ by ring,cos_add,cos_sub]
      ring

theorem hyper {z : ℝ} (h : A + B*z = cosh u) (j : ℕ) :
    (T A B j).eval z = cosh (j*u) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [T]
    | 1 => simpa [T] using h
    | j+2 =>
      rw [T,eval_sub,eval_mul,ih (j+1) (by omega),ih j (by omega)]
      simp only [eval_add,eval_mul,eval_C,eval_X]
      push_cast
      rw [show 2*A+2*B*z = 2*cosh u by linarith,
        show ((j:ℝ)+2)*u = ((j:ℝ)+1)*u+u by ring,
        show (j:ℝ)*u = ((j:ℝ)+1)*u-u by ring,cosh_add,cosh_sub]
      ring

def height (w : ℝ) := log (w + √(w^2-1))

theorem inverse {w : ℝ} (h : 1 ≤ w) : 0 ≤ height w ∧ cosh (height w) = w := by
  have sq : 0 ≤ w^2 - 1 := by nlinarith
  have p : 1 ≤ w + √(w^2-1) := by linarith [sqrt_nonneg (w^2-1)]
  have ne := zero_lt_one.trans_le p
  have e : (w + √(w^2-1))⁻¹ = w - √(w^2-1) := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [sq_sqrt sq]
  exact ⟨log_nonneg p,by rw [height,cosh_eq,exp_neg,exp_log ne,e]; ring⟩

theorem coeff_bound (hA : 1 ≤ A) (hB : 0 ≤ B) (i j n : ℕ) (hj : j ≤ n) :
    |(T A B j).coeff i| ≤ exp (n * height (A+B)) := by
  obtain ⟨hu,h⟩ := inverse (show 1 ≤ A+B by linarith)
  have v := hyper (show A+B*1 = cosh (height (A+B)) by rw [h,mul_one]) j
  rw [eval_eq_sum_range' (show (T A B j).natDegree < i+j+1 from
    (deg _ _ _).trans_lt (by omega))] at v
  simp only [one_pow,mul_one] at v
  rw [abs_of_nonneg (positive hA hB j i).1]
  refine (single_le_sum (f := (T A B j).coeff) (fun r _ => (positive hA hB j r).1)
    (mem_range.mpr (by omega : i < i+j+1))).trans ?_
  rw [v,cosh_eq]
  have a : (j:ℝ)*height (A+B) ≤ n * height (A+B) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hu
  linarith [exp_le_exp.mpr a,exp_le_exp.mpr
    (show -((j:ℝ)*height (A+B)) ≤ n*height (A+B) by
      linarith [mul_nonneg (Nat.cast_nonneg j) hu])]

#print axioms positive
#print axioms coeff_bound
end
end Passive.Exterior
