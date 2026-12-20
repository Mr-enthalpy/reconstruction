import Passive.Toeplitz.ToeplitzFejer

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc
open scoped ComplexConjugate
variable {z : ℂ}

theorem unit_norm (θ : ℝ) : ‖unitCircle θ‖ = 1 := by simp [unitCircle,Complex.norm_exp]

theorem circle_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f law :=
  (h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top

theorem eval_cont (P : ℂ[X]) : Continuous (fun z => P.eval z) := by
  simp_rw [Nodes.poly_eval (Nat.lt_succ_self P.natDegree)]
  fun_prop

def rotate (z : ℂ) (θ : ℝ) := z * conj (unitCircle θ)
def kernel (m : ℕ) (z : ℂ) (θ : ℝ) := (mask m).eval (rotate z θ)

theorem kernel_cont (m : ℕ) (z : ℂ) : Continuous (kernel m z) :=
  (eval_cont _).comp (show Continuous (rotate z) by unfold rotate unitCircle;fun_prop)

theorem rotate_norm (h : ‖z‖ = 1) (θ : ℝ) : ‖rotate z θ‖ = 1 := by
  rw [rotate,norm_mul,h,Complex.norm_conj,unit_norm,one_mul]

theorem avg_power (z : ℂ) (j : ℕ) : (∫ θ, rotate z θ ^ j ∂law) = (0:ℂ)^j := by
  have e := circle_pair 0 j
  simp only [pow_zero,one_mul] at e
  simp only [rotate,mul_pow,← map_pow,integral_const_mul,e]
  by_cases p : j = 0
  · simp [p]
  · simp [Ne.symm p,zero_pow p]

theorem avg_kernel (z : ℂ) (m : ℕ) : (∫ θ, kernel m z θ ∂law) = 1 := by
  have g (i : Fin (2^m)) : Integrable
      (fun θ => (mask m).coeff i.val * rotate z θ ^ i.val) law :=
    law_integrable (by unfold rotate unitCircle;fun_prop)
  simp only [kernel,Nodes.poly_eval (mask_degree m)]
  rw [integral_finset_sum _ (fun i _ => g i)]
  simp_rw [integral_const_mul,avg_power]
  rw [← Nodes.poly_eval (mask_degree m),mask_zero]

theorem avg_real (z : ℂ) (m : ℕ) : (∫ θ, (kernel m z θ).re ∂law) = 1 := by
  have e := integral_re (law_integrable (kernel_cont m z))
  rw [avg_kernel] at e
  exact e

theorem nonnegative (h : ‖z‖ = 1) (m : ℕ) (θ : ℝ) : 0 ≤ (kernel m z θ).re := by
  rw [kernel,realPart (rotate_norm h θ)]
  positivity

theorem avg_norm (h : ‖z‖ = 1) (m : ℕ) : (∫ θ, ‖kernel m z θ‖ ∂law) ≤ m+1 := by
  induction m with
  | zero => simp [kernel,mask,measureReal_def]
  | succ m ih =>
    have a := law_integrable (kernel_cont m z)
    have b : Integrable (fun θ => (kernel m z θ).re) law := a.re
    have d : ∀ θ, ‖kernel (m+1) z θ‖ ≤ ‖kernel m z θ‖ + (kernel m z θ).re := by
      intro θ
      have t := norm_sub_norm_le (kernel (m+1) z θ) (kernel m z θ)
      have v : ‖kernel (m+1) z θ-kernel m z θ‖ = (kernel m z θ).re := step_norm (rotate_norm h θ) m
      linarith
    have q := integral_mono (law_integrable (kernel_cont (m+1) z)).norm (a.norm.add b) d
    simp only [Pi.add_apply] at q
    rw [integral_add a.norm b,avg_real] at q
    push_cast
    linarith

#print axioms avg_norm
end
end Passive.Toeplitz
