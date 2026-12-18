import Passive.Shift
import Passive.Projection

/-! Identify the two leading columns and the three ideal tests directly
in the finite Euclidean pixel model. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Coherent
variable {d : ℕ} {s t : ℝ}

def pixels (n : ℕ) (x : ℕ → ℝ) : Space n := WithLp.toLp 2 fun i => x i.val

theorem geom_row (x : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    inner ℝ (geom n t) (pixels n x) = row t x 0 n := by
  have sum (l j : ℕ) : ∑ i : Fin l, x (j+i.val)*(-t)^i.val = row t x j l := by
    induction l generalizing j with
    | zero => simp [row]
    | succ l ih =>
      rw [Fin.sum_univ_succ,row,← ih,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
      simp only [Fin.val_zero,Nat.add_zero,pow_zero,mul_one,Fin.val_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show j+(i.val+1) = j+1+i.val by omega,pow_succ]
      ring
  rw [← sum,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,pixels,geom]

def firstLight (d : ℕ) : Space (d+2) := source 0
def secondLight (d : ℕ) : Space (d+2) := source (0 : Fin (d+1)).succ
def sceneAt (d : ℕ) (i : Fin 3) : Space (d+2) :=
  (5/4 : ℝ) • firstLight d + (if i = 0 ∨ i = 1 then (0:ℝ) else 1/4) • secondLight d
def testAt (s t : ℝ) (i : Fin 3) := if i = 1 then t else s

theorem scene_ok (d : ℕ) (i : Fin 3) :
    ‖sceneAt d i‖ ≤ 2 ∧ ∀ j, 0 ≤ sceneAt d i j := by
  unfold sceneAt firstLight secondLight
  constructor
  · apply (norm_add_le _ _).trans
    split <;> rw [norm_smul,norm_smul,source_norm,source_norm] <;> norm_num
  · intro j
    simp only [source,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
    split_ifs <;> norm_num

def middle (d : ℕ) (u : ℝ) : Space (d+2) →ₗ[ℝ] Space (d+3) :=
  u • (idealCamera (d+2)).slope

structure Columns (U W : Space (d+2) →ₗ[ℝ] Space (d+3)) : Prop where
  u₀ : U (firstLight d) = 0
  u₁ : U (secondLight d) = source 0
  w₀ : W (firstLight d) = pixels (d+3) kernel
  w₁ : W (secondLight d) = pixels (d+3) (fun j => kernel (if j = 0 then 1 else j-1))

theorem ideal_test {U W : Space (d+2) →ₗ[ℝ] Space (d+3)} (cols : Columns U W)
    (i : Fin 3) (s t A B H : ℝ) :
    let u := testAt s t i
    let w := geom (d+3) u
    let x := sceneAt d i
    ideal s t (d+2) i A B H = A*inner ℝ w (U x) +
      B*inner ℝ w (middle d u x) + H*inner ℝ w (W x) := by
  intro u w x
  have z : inner ℝ w (source 0) = 1 := by
    simp [w,geom,source,EuclideanSpace.inner_single_right]
  have one : inner ℝ w (middle d u (firstLight d)) = u := by
    simp [middle,idealCamera,real_inner_smul_right,embed_dot,firstLight,source,
      EuclideanSpace.single_apply,w,geom]
  have two : inner ℝ w (middle d u (secondLight d)) = -u^2 := by
    simp [middle,idealCamera,real_inner_smul_right,embed_dot,secondLight,source,
      EuclideanSpace.single_apply,w,geom]
    ring
  have col (v : ℕ → ℝ) : inner ℝ w (pixels (d+3) v) = row u v 0 (d+3) :=
    geom_row v u (d+3)
  simp only [x,sceneAt,map_add,map_smul,cols.u₀,cols.u₁,cols.w₀,cols.w₁,inner_add_right,
    real_inner_smul_right,inner_zero_right,z,one,two,col,ideal,first,second]
  simp only [u,testAt]
  split_ifs <;> grind

#print axioms ideal_test
end
end Passive.Sensor
