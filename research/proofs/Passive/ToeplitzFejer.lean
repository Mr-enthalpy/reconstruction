import Passive.NodeDual

/-! An analytic polynomial with Fejér real part. Each dyadic increment has
absolute value equal to the preceding real part, pointwise on the circle. -/
namespace Passive.Toeplitz
noncomputable section
open Polynomial
open scoped ComplexConjugate

def block : ℕ → ℂ[X]
  | 0 => 1
  | m+1 => (1+X^(2^m))*block m

def mask : ℕ → ℂ[X]
  | 0 => 1
  | m+1 => mask m + C ((2:ℂ)^m)⁻¹ * X * block m ^ 2

theorem block_degree (m : ℕ) : (block m).natDegree < 2^m := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,pow_succ]
    have a : (1+(X:ℂ[X])^(2^m)).natDegree ≤ 2^m :=
      (natDegree_add_le _ _).trans (by simp)
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right a _)) (by omega)

theorem mask_degree (m : ℕ) : (mask m).natDegree < 2^m := by
  induction m with
  | zero => simp [mask]
  | succ m ih =>
    rw [mask,pow_succ (2:ℕ) m]
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [max_lt_iff]
    refine ⟨by omega,lt_of_le_of_lt natDegree_mul_le ?_⟩
    have e := natDegree_C_mul_le (((2:ℂ)^m)⁻¹) X
    rw [natDegree_X] at e
    rw [natDegree_pow]
    have := block_degree m
    omega

theorem mask_zero (m : ℕ) : (mask m).eval 0 = 1 := by
  induction m with
  | zero => simp [mask]
  | succ m ih => simp [mask,ih]

theorem block_edge (m : ℕ) (z : ℂ) : (block m).eval z * (1-z) = 1-z^(2^m) := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,eval_mul,eval_add,eval_one,eval_pow,eval_X,mul_assoc,ih,pow_succ,pow_mul]
    ring

variable {z : ℂ}

theorem reverse (h : ‖z‖ = 1) (m : ℕ) :
    z^(2^m)*conj ((block m).eval z) = z*(block m).eval z := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    have e : z^(2^m)*conj (z^(2^m)) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h];simp
    rw [block,eval_mul,eval_add,eval_one,eval_pow,eval_X,map_mul,map_add,map_one,pow_succ,pow_mul]
    calc
      _ = (z^(2^m)+z^(2^m)*conj (z^(2^m)))*(z^(2^m)*conj ((block m).eval z)) := by ring
      _ = _ := by rw [e,ih];ring

theorem increment (h : ‖z‖ = 1) (m : ℕ) :
    (mask (m+1)).eval z = (mask m).eval z +
      ↑(‖(block m).eval z‖^2/(2:ℝ)^m)*z^(2^m) := by
  rw [mask,eval_add,eval_mul,eval_mul,eval_C,eval_X,eval_pow,Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  rw [div_eq_mul_inv]
  conv_rhs => rw [show ∀ x y u v : ℂ, x*y*u*v = x*u*(v*y) by intros;ring,reverse h]
  ring

theorem realPart (h : ‖z‖ = 1) (m : ℕ) :
    ((mask m).eval z).re = ‖(block m).eval z‖^2/(2:ℝ)^m := by
  induction m with
  | zero => simp [mask,block]
  | succ m ih =>
    rw [increment h,Complex.add_re,Complex.re_ofReal_mul,ih,block,eval_mul,eval_add,
      eval_one,eval_pow,eval_X,norm_mul,mul_pow,← Complex.normSq_eq_norm_sq (1+_),
      Complex.normSq_add,Complex.normSq_eq_norm_sq (z^_),norm_pow,h,pow_succ (2:ℝ)]
    simp [-map_pow]
    ring

theorem step_norm (h : ‖z‖ = 1) (m : ℕ) :
    ‖(mask (m+1)).eval z-(mask m).eval z‖ = ((mask m).eval z).re := by
  rw [increment h,add_sub_cancel_left,norm_mul,norm_pow,h,one_pow,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),realPart h]

theorem localization (h : ‖z‖ = 1) (m : ℕ) :
    ((mask m).eval z).re * ‖1-z‖^2 ≤ 4/(2:ℝ)^m := by
  rw [realPart h,div_mul_eq_mul_div,← mul_pow,← norm_mul,block_edge]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := norm_sub_le (1:ℂ) (z^(2^m))
  rw [norm_one,norm_pow,h,one_pow] at e
  nlinarith [norm_nonneg (1-z^(2^m))]

#print axioms step_norm
#print axioms localization
end
end Passive.Toeplitz
