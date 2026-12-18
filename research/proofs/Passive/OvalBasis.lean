import Passive.Ellipse

namespace Passive.Oval
noncomputable section
open Arc MeasureTheory Real Finset Polynomial Quantile Sensor
open scoped ComplexConjugate Matrix
variable {n : ℕ}

def coefficients (n : ℕ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => scale η j.val * (traceP η j.val).coeff i.val

def liftM (A : Matrix (Fin n) (Fin n) ℝ) := A.map Complex.ofRealHom

theorem lift_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liftM A i j = (A i j:ℂ) := rfl

theorem boundary (η : ℝ) (j : Fin n) (θ : ℝ) :
    feature (liftM (coefficients n η)) j (curve η θ) = normalized η j θ := by
  rw [normalized,← on_curve,eval₂_eq_sum_range' Complex.ofRealHom
    ((degree η j.val).trans_lt j.isLt),← Fin.sum_univ_eq_sum_range,mul_sum]
  simp only [feature,lift_apply,coefficients,Matrix.of_apply,Complex.ofReal_mul,mul_assoc]
  rfl

theorem cont (η : ℝ) : Continuous (curve η) := by unfold curve unitCircle; fun_prop

theorem base_diag (η : ℝ) (n : ℕ) :
    Diagonal law (liftM (coefficients n η)) (curve η) (fun _ => 1) := by
  refine ⟨fun j k => law_integrable (cont_feature _ (cont η) j k),?_⟩
  intro j k
  simp_rw [boundary,ortho,Fin.val_inj,Complex.ofReal_one]

theorem invertible (n : ℕ) (η : ℝ) : IsUnit (coefficients n η) := by
  have eq := slots (L := fun _ => 1) (base_diag η n) (base_diag η n) (∅ : Finset (Fin n))
  simp only [assigned,prod_empty,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at eq
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro z
  have h : (liftM (coefficients n η)).det = 0 := by
    change (Complex.ofRealHom.mapMatrix (coefficients n η)).det = 0
    rw [← RingHom.map_det,z,map_zero]
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
  exact (show (0:ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n).ne eq

def rotated (η : ℝ) (e : OrthonormalBasis (Fin n) ℝ (Space n)) :=
  mat e * liftM (coefficients n η)

theorem combine (η : ℝ) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (j : Fin n) (z : ℂ) :
    feature (rotated η e) j z =
      ∑ i, (e j i:ℂ) * feature (liftM (coefficients n η)) i z := by
  simp only [feature,rotated,Matrix.mul_apply,mat,Matrix.of_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem rotated_diag (η : ℝ) (e : OrthonormalBasis (Fin n) ℝ (Space n)) :
    Diagonal law (rotated η e) (curve η) (fun _ => 1) := by
  refine ⟨fun j k => law_integrable (cont_feature _ (cont η) j k),?_⟩
  intro j k
  let t (i l : Fin n) (θ : ℝ) :=
    ((e j i * e k l : ℝ) : ℂ) * (normalized η i θ * conj (normalized η l θ))
  have ht (i l : Fin n) : Integrable (t i l) law := law_integrable (by
    unfold t normalized wave unitCircle
    fun_prop)
  have eq (θ : ℝ) :
      feature (rotated η e) j (curve η θ) * conj (feature (rotated η e) k (curve η θ)) =
      ∑ i, ∑ l, t i l θ := by
    simp only [combine,boundary,map_sum,sum_mul,map_mul,Complex.conj_ofReal]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    unfold t
    rw [Complex.ofReal_mul]
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun l _ => ht i l))]
  have rowInt (i : Fin n) : (∫ θ, ∑ l, t i l θ ∂law) = ↑(e j i * e k i) := by
    rw [integral_finset_sum _ (fun l _ => ht i l)]
    simp only [t,integral_const_mul,ortho,Fin.val_inj]
    simp
  simp_rw [rowInt]
  have h := orthonormal_iff_ite.mp e.orthonormal j k
  rw [real_inner_comm] at h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    star_trivial] at h
  rw [← Complex.ofReal_sum]
  change ((∑ i, e j i * e k i : ℝ) : ℂ) = _
  change (∑ i, e j i * e k i) = _ at h
  rw [h]
  split <;> simp

theorem eval_boundary (η : ℝ) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (j : Fin n)
    (θ : ℝ) : ‖feature (rotated η e) j (curve η θ)‖^2 ≤ 2*(n:ℝ) := by
  have h : ∑ i, (e j i)^2 = 1 := by
    have g := orthonormal_iff_ite.mp e.orthonormal j j
    rw [EuclideanSpace.inner_eq_star_dotProduct,if_pos rfl] at g
    simpa [dotProduct,pow_two] using g
  rw [combine]
  simp_rw [boundary]
  apply (sum_bound _).trans
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Fintype.card_fin]
  have b : ∑ i, (e j i)^2 * ‖normalized η i θ‖^2 ≤ ∑ i, (e j i)^2 * 2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound η i θ) (sq_nonneg _)
  rw [← sum_mul,h,one_mul] at b
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)

#print axioms invertible
#print axioms rotated_diag
#print axioms eval_boundary
end
end Passive.Oval
