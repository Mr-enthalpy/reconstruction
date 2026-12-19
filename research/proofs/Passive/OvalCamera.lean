import Passive.OvalNormal

namespace Passive.Ellipse
noncomputable section
open Sensor Kernel Real Boundary Finset
variable {d : ℕ} {e l t s : ℝ}

def discard (d : ℕ) : Space (d+1) →ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (fun i => x i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def leftPath (d : ℕ) : Space (d+1) →ₗ[ℝ] Space (d+2) :=
  (embed (fun i : Fin d => i.castSucc.castSucc)).comp (discard d)

theorem left_norm (x : Space (d+1)) : ‖leftPath d x‖ ≤ ‖x‖ := by
  have hi : Function.Injective (fun i : Fin d => i.castSucc.castSucc) := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val (n := d+2)) h)
  rw [leftPath,LinearMap.comp_apply,embed_norm hi,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

def camera (d : ℕ) (e l : ℝ) : Camera (d+1) (d+2) :=
  ⟨(1+e)⁻¹ • (embed Fin.succ + e • leftPath d), ((1+l*e)/(1+e)) • embed Fin.castSucc⟩

theorem equation23 (e l t : ℝ) (x : Space (d+1)) :
    (camera d e l).op t x = (1+e)⁻¹ •
      (embed Fin.succ x + (e • leftPath d x + flux e l t • embed Fin.castSucc x)) := by
  simp only [camera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,smul_add,
    smul_smul,add_assoc,flux]
  rw [show t*((1+l*e)/(1+e)) = (1+e)⁻¹*((1+l*e)*t) by ring]

theorem left_dot (e s : ℝ) (x : Space (d+1)) :
    inner ℝ (Arc.raw (d+2) e s) (leftPath d x) =
      ∑ i : Fin (d+1), x i*p e (-s) i.val := by
  rw [leftPath,LinearMap.comp_apply,embed_dot,Fin.sum_univ_succ]
  simp only [Fin.val_zero,p,mul_zero,zero_add]
  rfl

theorem annihilate (e l t : ℝ) (x : Space (d+1)) :
    inner ℝ (Arc.raw (d+2) e (flux e l t)) ((camera d e l).op t x) = 0 := by
  rw [equation23,real_inner_smul_right,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,embed_dot,embed_dot,left_dot]
  apply mul_eq_zero_of_right
  simp only [mul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  let s := flux e l t
  change x i * p e (-s) (i.val+2) +
    (e*(x i*p e (-s) i.val)+s*(x i*p e (-s) (i.val+1))) = 0
  rw [p]
  ring

theorem raw_bound (h : Range e s) (j : ℕ) : |p e (-s) (j+1)| ≤ (1/3:ℝ)^j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [p]
  | one =>
    simp [p,abs_of_nonneg h.left]
    linarith [h.right]
  | more j a b =>
    rw [p]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg h.left,abs_of_nonneg h.lo]
    refine (add_le_add (mul_le_mul h.right b (abs_nonneg _) (by norm_num))
      (mul_le_mul h.hi a (abs_nonneg _) (by norm_num))).trans ?_
    rw [pow_succ (1/3:ℝ) (j+1),pow_succ (1/3:ℝ) j]
    linarith [show 0 < (1/3:ℝ)^j by positivity]

theorem raw_sq (h : Range e s) (n : ℕ) : ‖Arc.raw n e s‖^2 ≤ 9/8 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (b := ∑ i : Fin n, ((1/3:ℝ)^i.val)^2) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (raw_bound h _) 2
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_pow,Fin.val_succ,pow_succ (1/3:ℝ),mul_pow,← sum_mul]
    linarith

#print axioms equation23
#print axioms annihilate
#print axioms raw_sq
end
end Passive.Ellipse
