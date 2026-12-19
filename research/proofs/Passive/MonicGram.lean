import Passive.ArcShift

namespace Passive.Monic
noncomputable section
open Sensor Principal Arc Cosine Real Matrix
variable {a b : ℝ} (h : a < b) (z : ℝ) {n : ℕ}

def G (n : ℕ) : Space n →ₗ[ℝ] Space n :=
  LinearMap.id + z • gram (family n h 0).cont

def mat (n : ℕ) := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (G h z n)

def det (n : ℕ) := (mat h z n).det

theorem mat_act (p : Space n) : mat h z n *ᵥ ⇑p = ⇑(G h z n p) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have r (x : Space n) : ⇑(e.repr x) = ⇑x := by
    funext i
    unfold e
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
    rfl
  have m := LinearMap.toMatrix_mulVec_repr e e (G h z n) p
  rw [r,r] at m
  exact m

theorem pair (p q : Space n) : inner ℝ p (G h z n q) =
    inner ℝ p q + z*avg (fun θ => inner ℝ (raw n 0 (point a b θ)) q *
      inner ℝ (raw n 0 (point a b θ)) p) := by
  rw [G,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,inner_add_right,
    real_inner_smul_right,Arc.test]
  rfl

theorem entry (i j : Fin n) : mat h z n i j =
    (if i = j then 1 else 0) + z*avg (fun θ => (-point a b θ)^j.val * (-point a b θ)^i.val) := by
  rw [mat,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,pair,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal]
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right,raw_zero,geom]

theorem principal (n : ℕ) :
    (mat h z (n+1)).submatrix Fin.castSucc Fin.castSucc = mat h z n := by
  ext i j
  simp [entry]

theorem diagonal (n : ℕ) :
    det h z n = ∏ i : Fin n, (1+z*values (symmetric (family n h 0).cont) i) := by
  let t := symmetric (family n h 0).cont
  let e := axes t
  have eq : LinearMap.toMatrix e.toBasis e.toBasis (G h z n) =
      Matrix.diagonal (fun i => 1+z*values t i) := by
    ext i j
    have act : gram (family n h 0).cont (e j) = values t j • e j := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using t.apply_eigenvectorBasis (dim n) j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,G,LinearMap.add_apply,
      LinearMap.id_apply,LinearMap.smul_apply,act,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,Matrix.diagonal_apply]
    by_cases k : i=j <;> simp [k]
  rw [det,mat,LinearMap.det_toMatrix,← LinearMap.det_toMatrix e.toBasis,eq,Matrix.det_diagonal]

theorem det_pos (p : 0 < z) (n : ℕ) : 0 < det h z n := by
  rw [diagonal]
  apply Finset.prod_pos
  intro i _
  exact add_pos zero_lt_one (mul_pos p (Arc.positive h 0 i.isLt))

theorem quadratic (p : 0 < z) (x : Space n) : 0 ≤ inner ℝ x (G h z n x) := by
  rw [pair,real_inner_self_eq_norm_sq]
  refine add_nonneg (sq_nonneg _) (mul_nonneg p.le ?_)
  have c : Continuous (fun θ => inner ℝ (raw n 0 (point a b θ)) x) :=
    ((family n h 0).series x).cont
  exact (avg_const 0).symm.le.trans (avg_le continuous_const (c.mul c) (fun _ => mul_self_nonneg _))

theorem symm (x y : Space n) : inner ℝ x (G h z n y) = inner ℝ y (G h z n x) := by
  rw [pair,pair,real_inner_comm x y]
  simp_rw [mul_comm (inner ℝ _ y)]

#print axioms mat_act
#print axioms principal
#print axioms diagonal
#print axioms det_pos
end
end Passive.Monic
