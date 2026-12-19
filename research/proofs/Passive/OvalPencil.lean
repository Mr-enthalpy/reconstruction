import Passive.OvalLaw

namespace Passive.Oval
noncomputable section
open MeasureTheory Arc Quantile Finset
open scoped Matrix ComplexConjugate
variable {n d : ℕ} {a b : ℝ}
abbrev Coeff (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def form (A : Coeff n) (X : ℝ → ℂ) : Coeff n :=
  Matrix.of fun i j => ∫ θ, feature A i (X θ) * conj (feature A j (X θ)) ∂law

theorem diagonal_form {A : Coeff n} {X : ℝ → ℂ} {L : Fin n → ℝ}
    (h : Diagonal law A X L) :
    form A X = Matrix.diagonal (fun i => (L i:ℂ)) := by
  ext i j
  simp only [form,Matrix.of_apply,h.diag,Matrix.diagonal_apply]

theorem transform (D A : Coeff n) {X : ℝ → ℂ} (hc : Continuous X) :
    form (D*A) X = D * form A X * Dᴴ := by
  ext i j
  let t (k l : Fin n) (θ : ℝ) :=
    (D i k * conj (D j l)) * (feature A k (X θ) * conj (feature A l (X θ)))
  have ht (k l : Fin n) : Integrable (t k l) law :=
    (law_integrable (cont_feature A hc k l)).const_mul _
  have e (k : Fin n) (z : ℂ) : feature (D*A) k z = ∑ r, D k r * feature A r z := by
    simp only [feature,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have q (θ : ℝ) : feature (D*A) i (X θ) * conj (feature (D*A) j (X θ)) =
      ∑ k, ∑ l, t k l θ := by
    simp only [e,map_sum,map_mul,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    unfold t
    ring
  simp only [form,Matrix.of_apply,q]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => ht k l))]
  simp only [integral_finset_sum _ (fun l _ => ht _ l),t,integral_const_mul,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  change (D i k * conj (D j l)) * _ = _ * conj (D j l)
  ring

theorem regular {A : Coeff n} {X : ℝ → ℂ}
    (h : Diagonal law A X (fun _ => 1)) : IsUnit A := by
  have eq := slots (L := fun _ => 1) h h (∅ : Finset (Fin n))
  simp only [assigned,prod_empty,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at eq
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro z
  rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
  exact (show (0:ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n).ne eq

theorem factorization {A B : Coeff n} {X Y : ℝ → ℂ} {L : Fin n → ℝ}
    (cx : Continuous X) (cy : Continuous Y)
    (hx : Diagonal law A X L) (hy : Diagonal law A Y (fun _ => 1))
    (hb : IsUnit B) :
    (form B Y).det ≠ 0 ∧ ∀ z : ℂ, (form B X - z • form B Y).det =
      (form B Y).det * ∏ i, ((L i : ℂ) - z) := by
  let D := B * A⁻¹
  have ha := regular hy
  have hd : IsUnit D := hb.mul (Matrix.isUnit_nonsing_inv_iff.mpr ha)
  have e : D * A = B := by
    rw [show D = B * A⁻¹ from rfl,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),Matrix.mul_one]
  have p := transform D A cx
  have q := transform D A cy
  rw [e,diagonal_form hx] at p
  rw [e,diagonal_form hy] at q
  simp only [Complex.ofReal_one,Matrix.diagonal_one,Matrix.mul_one] at q
  rw [p,q]
  constructor
  · rw [Matrix.det_mul,Matrix.det_conjTranspose]
    have g := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hd)
    exact mul_ne_zero g (star_ne_zero.mpr g)
  intro z
  have g : Matrix.diagonal (fun i => (L i:ℂ)) - z • (1 : Coeff n) =
      Matrix.diagonal (fun i => (L i:ℂ) - z) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have r := congrArg (fun M : Coeff n => D * M * Dᴴ) g
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] at r
  rw [r,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_mul D Dᴴ]
  exact mul_right_comm ..

theorem generalized (ab : a < b) (η : ℝ) {B : Coeff (d+2)} (hb : IsUnit B) :
    (form B (curve η)).det ≠ 0 ∧ ∀ z : ℂ, (form B (Arc.segment a b) - z • form B (curve η)).det =
      (form B (curve η)).det * ∏ i : Fin (d+2), ((spectrum d ab η i:ℂ) - z) :=
  factorization (by unfold Arc.segment point; fun_prop) (cont η)
    (segment_orthogonal ab η) (rotated_diag _ _) hb

theorem triangular {A : Coeff n}
    (zero : ∀ i j, i < j → A i j = 0) (lead : ∀ i, A i i ≠ 0) :
    IsUnit A := by
  have h : A.BlockTriangular OrderDual.toDual := fun i j hij => zero i j hij
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_of_lowerTriangular _ h]
  exact prod_ne_zero_iff.mpr fun i _ => lead i

theorem energy_zero (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/2)
    {η : ℝ} (hl : 0 ≤ η) (he : η < 1) : Charge.ovalF a b η 0 = 0 := by
  have g := Charge.equation6_oval (d := id) (j := fun _ => 0) lo ab hi hl he
    (Filter.tendsto_atTop_mono (fun i => Nat.le_add_right i 2) Filter.tendsto_id)
    (Filter.Eventually.of_forall (fun _ => Nat.zero_le _)) le_rfl zero_le_one
    (by simp [Quantile.mass])
  simp only [range_zero,sum_empty,zero_div] at g
  exact neg_eq_zero.mp (tendsto_nhds_unique g tendsto_const_nhds)

#print axioms triangular
#print axioms energy_zero
#print axioms transform
#print axioms generalized
end
end Passive.Oval
