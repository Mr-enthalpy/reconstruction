import Passive.MonicGram

namespace Passive.Monic
noncomputable section
open Sensor Real
open scoped Matrix
variable {a b : ℝ} (h : a < b) {z : ℝ}

def pivot (h : a < b) (z : ℝ) (n : ℕ) := det h z (n+1)/det h z n

theorem cramer_last (z : ℝ) (n : ℕ) :
    (mat h z (n+1)).cramer (Pi.single (Fin.last n) 1) (Fin.last n) = det h z n := by
  rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single]
  simp only [MulOpposite.op_one,one_smul,Matrix.col_apply,Matrix.adjugate_fin_succ_eq_det_submatrix,
    Fin.succAbove_last,principal,Fin.val_last,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  rfl

theorem stationary (p : 0 < z) (n : ℕ) : ∃ v : Space (n+1), v (Fin.last n) = 1 ∧
    ∀ x : Space (n+1), inner ℝ x (G h z (n+1) v) = pivot h z n * x (Fin.last n) := by
  let i := Fin.last n
  let A := mat h z (n+1)
  let w : Space (n+1) := WithLp.toLp 2 (A.cramer (Pi.single i 1))
  have e : G h z (n+1) w = det h z (n+1) • EuclideanSpace.single i 1 := by
    have m := mat_act h z w
    change A *ᵥ (A.cramer (Pi.single i 1)) = _ at m
    rw [Matrix.mulVec_cramer] at m
    ext j
    exact (congrFun m j).symm
  refine ⟨(det h z n)⁻¹ • w,?_,?_⟩
  · change (det h z n)⁻¹ * ((mat h z (n+1)).cramer (Pi.single (Fin.last n) 1) (Fin.last n)) = 1
    rw [cramer_last,inv_mul_cancel₀ (det_pos h z p n).ne']
  intro x
  rw [map_smul,e,real_inner_smul_right,real_inner_smul_right,real_inner_comm,
    EuclideanSpace.inner_single_left,pivot]
  simp only [map_one,one_mul,i,div_eq_mul_inv]
  ring

theorem minimum (p : 0 < z) (n : ℕ) :
    ∃ v : Space (n+1), v (Fin.last n) = 1 ∧ inner ℝ v (G h z _ v) = pivot h z n ∧
      ∀ x : Space (n+1), x (Fin.last n) = 1 → pivot h z n ≤ inner ℝ x (G h z _ x) := by
  obtain ⟨v,f,g⟩ := stationary h p n
  refine ⟨v,f,by rw [g,f,mul_one],?_⟩
  intro x u
  have d := quadratic h z p (x-v)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,symm h z v x,g,g,f,u] at d
  linarith

#print axioms minimum
end
end Passive.Monic
