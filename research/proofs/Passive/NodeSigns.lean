import Passive.NodeBounds

namespace Passive.Nodes
noncomputable section
open Finset Polynomial Leak
variable {n : ℕ} {v : Fin n → ℝ} {p : ℝ[X]}

theorem signed_basis (hv : StrictAnti v) (neg : ∀ i, v i ≤ 0) (i : Fin n) (l : ℕ) :
    |(Lagrange.basis univ v i).coeff l| =
      (-1:ℝ)^i.val * (Lagrange.basis univ v i).coeff l := by
  let s := univ.erase i
  let d := fun j => if j < i then (-1:ℝ) else 1
  have ds : ∏ j ∈ s, d j = (-1:ℝ)^i.val := by
    have e : s.filter (· < i) = Iio i := by
      ext j
      simp [s,and_iff_right_of_imp fun h : j < i => h.ne]
    unfold d
    rw [← prod_filter,e,prod_const,Fin.card_Iio]
  let f := fun j => C (d j) * Lagrange.basisDivisor (v i) (v j)
  have h (j) (hj : j ∈ s) (r : ℕ) : 0 ≤ (f j).coeff r := by
    have c : 0 ≤ d j * (v i-v j)⁻¹ := by
      unfold d
      split
      · rename_i lt
        exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
          (inv_nonpos.mpr (sub_nonpos.mpr (hv lt).le))
      · rename_i no
        have lt := lt_of_le_of_ne (le_of_not_gt no) (mem_erase.mp hj).1.symm
        exact mul_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr (hv lt).le))
    rw [show f j = C (d j * (v i-v j)⁻¹) * (X - C (v j)) by
      rw [map_mul,mul_assoc]; rfl,coeff_C_mul,coeff_sub,coeff_X,coeff_C]
    apply mul_nonneg c
    split_ifs <;> linarith [neg j]
  have good (t : Finset (Fin n)) (ht : t ⊆ s) (r : ℕ) : 0 ≤ (∏ j ∈ t, f j).coeff r := by
    induction t using Finset.induction_on generalizing r with
    | empty => simp only [prod_empty,coeff_one]; split <;> simp
    | @insert j t hj ih =>
      rw [prod_insert hj,coeff_mul]
      exact sum_nonneg fun x _ => mul_nonneg (h j (ht (mem_insert_self ..)) _)
        (ih ((subset_insert ..).trans ht) _)
  have b := good s (Subset.refl _) l
  unfold f at b
  rw [prod_mul_distrib,← map_prod,ds,coeff_C_mul] at b
  change 0 ≤ (-1:ℝ)^i.val * (Lagrange.basis univ v i).coeff l at b
  simpa [abs_mul] using (abs_of_nonneg b)

theorem coefficients_at (hv : Function.Injective v) (hp : p.natDegree < n) (l : ℕ) :
    p.coeff l = ∑ i, p.eval (v i) * (Lagrange.basis univ v i).coeff l := by
  have g := Lagrange.eq_interpolate (s := univ) (f := p) hv.injOn
    (degree_le_natDegree.trans_lt (by rw [card_univ,Fintype.card_fin]; exact_mod_cast hp))
  have e := congrArg (fun q : ℝ[X] => q.coeff l) g
  simpa only [Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul] using e

theorem envelope (hv : StrictAnti v) (neg : ∀ i, v i ≤ 0)
    (hp : p.natDegree < n) (alt : ∀ i, p.eval (v i) = (-1:ℝ)^i.val)
    (u : V n) {M : ℝ} (bd : ∀ i, |∑ l, u l * v i ^ l.val| ≤ M) (j : Fin n) :
    |u j| ≤ M * p.coeff j.val := by
  have e : u j = ∑ i, (∑ l, u l * v i ^ l.val) * (Lagrange.basis univ v i).coeff j.val := by
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have id (l : Fin n) := coefficients_at hv.injective
      (p := (X:ℝ[X])^l.val) (by simp) j.val
    simp only [eval_pow,eval_X,coeff_X_pow] at id
    simp_rw [← id]
    simp [Fin.val_inj]
  rw [e,coefficients_at hv.injective hp,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,alt]
  have g := mul_le_mul_of_nonneg_right (bd i) (abs_nonneg ((Lagrange.basis univ v i).coeff j.val))
  rw [← signed_basis hv neg i]
  exact g

#print axioms signed_basis
#print axioms envelope
end
end Passive.Nodes
