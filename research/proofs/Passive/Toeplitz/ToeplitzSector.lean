import Passive.Toeplitz.ToeplitzPower

namespace Passive.Toeplitz
noncomputable section
open Real Polynomial
open scoped ComplexConjugate
variable {θ T : ℝ} {n m : ℕ} {z a w : ℂ}

theorem quarter (p : ‖w‖ = 1) (e : ‖w-1‖ ≤ 1/2) (h : ‖z-1‖ ≤ 1/4) :
    1/4 ≤ (w*z).re := by
  have m : ‖w*z-1‖ ≤ 3/4 := by
    rw [show w*z-1 = w*(z-1)+(w-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,p,one_mul]
    linarith
  have r := (abs_le.mp ((Complex.abs_re_le_norm _).trans m)).1
  rw [Complex.sub_re,Complex.one_re] at r
  linarith

theorem rotated (h : 24*‖z‖^2+1 ≤ (n:ℝ)) (e : |z.im-θ| ≤ 1/4) :
    exp z.re/4 ≤ (Complex.exp (-(θ*Complex.I))*(1+z/n)^n).re := by
  let u := ↑(z.im-θ)*Complex.I
  have b : ‖u‖ ≤ 1/4 := by simpa only [u,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using e
  have m := quarter (w := Complex.exp u) (Complex.norm_exp_ofReal_mul_I _)
    ((Complex.norm_exp_sub_one_le (by linarith : ‖u‖ ≤ 1)).trans (by linarith))
    (relative_exp h)
  have eq : Complex.exp (-(θ*Complex.I))*(1+z/n)^n =
      (exp z.re:ℂ)*(Complex.exp u*((1+z/n)^n*Complex.exp (-z))) := by
    rw [Complex.ofReal_exp]
    have k : -(θ*Complex.I) = ↑z.re + u + -z := by
      unfold u
      apply Complex.ext <;> simp
      ring
    rw [k,Complex.exp_add,Complex.exp_add]
    ring
  rw [eq,Complex.re_ofReal_mul]
  linarith [mul_le_mul_of_nonneg_left m (exp_pos z.re).le]

theorem sector (angle : a = (‖a‖:ℂ)*Complex.exp (θ*Complex.I))
    (p : ‖z‖ ≤ T) (h : 24*T^2+1 ≤ (n:ℝ)) (e : |z.im-θ| ≤ 1/4) :
    ‖a‖*(exp (-T)/4) ≤ (a*conj ((1+z/n)^n)).re := by
  have q : 24*‖z‖^2+1 ≤ (n:ℝ) := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) p 2]
  have c : -T ≤ z.re := (abs_le.mp ((Complex.abs_re_le_norm z).trans p)).1
  have eq : conj a = (‖a‖:ℂ)*Complex.exp (-(θ*Complex.I)) := by
    simpa only [map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg]
      using congrArg (fun w : ℂ => conj w) angle
  conv_rhs => rw [← Complex.conj_re, map_mul, eq,starRingEnd_self_apply,mul_assoc,Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (div_le_div_of_nonneg_right (exp_le_exp.mpr c) (by norm_num : (0:ℝ) ≤ 4)).trans (rotated q e)

def multiplier (f : ℂ → ℝ) (m n : ℕ) :=
  (1 + C ((n:ℂ)⁻¹*Complex.I)*lift m f)^n

theorem degree (f : ℂ → ℝ) (m n : ℕ) :
    (multiplier f m n).natDegree ≤ n * 2^m := by
  rw [multiplier,natDegree_pow]
  apply Nat.mul_le_mul_left
  apply (natDegree_add_le _ _).trans
  rw [max_le_iff]
  exact ⟨by simp,(natDegree_C_mul_le _ _).trans (lift_degree _ _)⟩

theorem Phase.corrector {f : ℂ → ℝ} {B L : ℝ} (g : Phase f B L)
    (p : ‖w‖ = 1) (angle : a = (‖a‖:ℂ)*Complex.exp (f w*Complex.I))
    (l : 64*L^2 ≤ (2:ℝ)^m) (h : 24*(B*(m+1))^2+1 ≤ (n:ℝ)) :
    ‖(multiplier f m n).eval w‖ ≤ exp (B*(m+1)) ∧
    ‖a‖*(exp (-(B*(m+1)))/4) ≤ (a*conj ((multiplier f m n).eval w)).re := by
  let v := Complex.I*(lift m f).eval w
  have q : ‖v‖ ≤ B*(m+1) := by simpa [v] using g.norm p m
  have e : |v.im-f w| ≤ 1/4 := by simpa [v] using g.approx p l
  have eq : (multiplier f m n).eval w = (1+v/n)^n := by
    rw [multiplier,eval_pow,eval_add,eval_mul,eval_C,eval_one]
    unfold v
    ring
  rw [eq]
  exact ⟨(abs_exp (by nlinarith : 0 < (n:ℝ))).trans (exp_le_exp.mpr q),sector angle q h e⟩

#print axioms Phase.corrector
end
end Passive.Toeplitz
