import Passive.OvalSpectral

namespace Passive.Oval
noncomputable section
open Sensor Principal Real Arc Polynomial Finset
variable {a b e s : ℝ} {n m : ℕ}

theorem eval_trace (e s : ℝ) (j : ℕ) :
    (traceP e j).eval (-s) = (-1:ℝ)^j*Ellipse.P e s j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [traceP,Ellipse.P]
  | one => simp [traceP,Ellipse.P]
  | more j p q =>
    rw [traceP,eval_sub,eval_mul,eval_X,eval_mul,eval_C,p,q,Ellipse.P,pow_succ (-1 : ℝ) (j+1),
      pow_succ (-1 : ℝ) j]
    ring

theorem entry (n : ℕ) (e s : ℝ) (i : Fin n) :
    rays n e s i = scale e i.val*((-1:ℝ)^i.val*Ellipse.P e s i.val) := by
  rw [← eval_trace,eval_eq_sum_range' ((degree e i.val).trans_lt i.isLt),
    ← Fin.sum_univ_eq_sum_range,mul_sum]
  unfold rays
  rw [raw_zero]
  change (∑ j : Fin n, (scale e i.val * (traceP e i.val).coeff j.val) * (-s)^j.val) = _
  simp only [mul_assoc]

theorem entry_bound (h : Ellipse.Range e s) (i : Fin n) :
    |rays n e s i| ≤ 2*(1/2:ℝ)^i.val := by
  have j : |scale e i.val| ≤ 1 := by
    have m : 1 ≤ mass e i.val := by unfold mass; split <;> nlinarith [sq_nonneg (e^i.val)]
    have r : 1 ≤ √(mass e i.val) := by simpa using Real.sqrt_le_sqrt m
    rw [scale,abs_inv,abs_of_nonneg (sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ r
  rw [entry,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact ((mul_le_of_le_one_left (abs_nonneg _) j).trans (Ellipse.bound h _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))

def headMap (n m : ℕ) : Space (n+m) →ₗ[ℝ] Space n :=
  (coords n).symm.toLinearMap.comp ((Long.cut n m).comp (coords (n+m)).toLinearMap)

def appendMap (n m : ℕ) : Space n →ₗ[ℝ] Space (n+m) :=
  (coords (n+m)).symm.toLinearMap.comp ((Long.pad n m).comp (coords n).toLinearMap)

theorem head_norm (p : Space (n+m)) : ‖headMap n m p‖ ≤ ‖p‖ := by
  rw [← norm_coords,← norm_coords p,headMap]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact Long.cut_le _

theorem append_norm (p : Space n) : ‖appendMap n m p‖ = ‖p‖ := by
  rw [← norm_coords,← norm_coords p,appendMap]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,Long.padded]

theorem adj (p : Space n) (q : Space (n+m)) :
    inner ℝ (appendMap n m p) q = inner ℝ p (headMap n m q) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_add,
    appendMap,headMap,coords,Long.pad,Long.cut]

theorem ray_head (n m : ℕ) (e s : ℝ) :
    headMap n m (rays (n+m) e s) = rays n e s := by
  ext i
  change rays (n+m) e s (Fin.castAdd m i) = rays n e s i
  rw [entry,entry]
  rfl

theorem inner_prefix (p : Space n) (m : ℕ) (e s : ℝ) :
    inner ℝ (rays (n+m) e s) (appendMap n m p) = inner ℝ (rays n e s) p := by
  rw [real_inner_comm,adj,ray_head,real_inner_comm]

#print axioms entry
#print axioms entry_bound
#print axioms adj
#print axioms ray_head
end
end Passive.Oval
