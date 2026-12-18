import Passive.OvalIntegral
import Mathlib.LinearAlgebra.Matrix.Block

namespace Passive.Oval
noncomputable section
open Arc Real Finset Polynomial Quantile

def weight (η : ℝ) (j : ℕ) := if j = 0 then 1 else 1+(η^j)^2

theorem top (η : ℝ) (j : ℕ) :
    (traceP η (j+1)).coeff (j+1) = 1 := by
  induction j with
  | zero => simp [traceP]
  | succ j ih =>
    rw [traceP,coeff_sub,coeff_X_mul,ih,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((degree η j).trans_lt (by omega))]
    ring

theorem diagonal (η : ℝ) (j : ℕ) :
    (scale η j * (traceP η j).coeff j)^2 * weight η j = 1 := by
  cases j with
  | zero =>
    rw [mul_pow,mul_assoc]
    have e : ((traceP η 0).coeff 0)^2 * weight η 0 = mass η 0 := by
      norm_num [weight,mass,traceP]
    rw [e,cancel]
  | succ j =>
    rw [top,mul_one]
    simpa [mass,weight] using cancel η (j+1)

theorem volume_det (n : ℕ) (η : ℝ) :
    ‖(liftM (coefficients n η)).det‖^2 * (∏ i : Fin n, weight η i) = 1 := by
  have h : (liftM (coefficients n η)).BlockTriangular OrderDual.toDual := by
    intro i j h
    have u : i.val < j.val := h
    rw [lift_apply,coefficients,Matrix.of_apply,
      coeff_eq_zero_of_natDegree_lt ((degree η i.val).trans_lt u),mul_zero,Complex.ofReal_zero]
  rw [Matrix.det_of_lowerTriangular _ h,norm_prod,← prod_pow,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [lift_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact diagonal η i

theorem volume (n : ℕ) (a b η : ℝ) :
    mixed law (Arc.segment a b) (curve η) (∅ : Finset (Fin n)) =
      n.factorial * (∏ i : Fin n, weight η i) := by
  have eq := slots (L := fun _ => 1) (base_diag η n) (base_diag η n) (∅ : Finset (Fin n))
  simp only [assigned,prod_empty,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at eq
  rw [← eq,mul_right_comm,volume_det,one_mul]
  simp [mixed]

theorem volume_bounds (n : ℕ) (a b : ℝ) {η : ℝ} (lo : 0 ≤ η) (hi : η ≤ 1) :
    (n.factorial:ℝ) ≤ mixed law (Arc.segment a b) (curve η) (∅ : Finset (Fin n)) ∧
    mixed law (Arc.segment a b) (curve η) (∅ : Finset (Fin n)) ≤ n.factorial * (2:ℝ)^n := by
  rw [volume]
  have h (i : Fin n) : 1 ≤ weight η i ∧ weight η i ≤ 2 := by
    unfold weight
    split
    · norm_num
    · have g := pow_le_one₀ lo hi (n := i.val)
      exact ⟨le_add_of_nonneg_right (sq_nonneg _),by nlinarith [pow_nonneg lo i.val]⟩
  have w := prod_le_prod (s := univ) (fun (_ : Fin n) _ => (zero_le_one : (0:ℝ) ≤ 1))
    (fun i _ => (h i).1)
  rw [prod_const_one] at w
  refine ⟨le_mul_of_one_le_right (by positivity) w,?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g := prod_le_prod (s := univ) (fun i _ => zero_le_one.trans (h i).1)
    (fun i _ => (h i).2)
  simpa using g

#print axioms volume
#print axioms volume_bounds
end
end Passive.Oval
