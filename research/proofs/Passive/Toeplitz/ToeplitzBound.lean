import Passive.Toeplitz.ToeplitzForm

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc
open scoped ComplexConjugate
variable {d n : ℕ} {a : ℂ → ℂ} {M : ℝ}

theorem energy_int (x : Ray.Space d) :
    Integrable (fun θ => ‖signal x (unitCircle θ)‖^2) law :=
  circle_int ((show Continuous _ from signal_cont x).norm.pow 2)

theorem pairing_int (p : Regular a) (x : Ray.Space d) (y : Ray.Space n) :
    Integrable (fun θ => a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ))) law :=
  law_integrable ((Continuous.mul p (signal_cont x)).mul
    (show Continuous (fun θ => conj (signal y (unitCircle θ))) by
      have v : Continuous (fun θ => signal y (unitCircle θ)) := signal_cont y
      fun_prop))

theorem bessel {x : Ray.Space d} {y : Ray.Space n}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a z‖ ≤ M)
    (e : inner ℂ y y = ∫ θ, a (unitCircle θ)*signal x (unitCircle θ)*
      conj (signal y (unitCircle θ)) ∂law) : ‖y‖ ≤ M*‖x‖ := by
  have mp := (norm_nonneg _).trans (h 1 norm_one)
  have u : Integrable (fun θ => M^2*‖signal x (unitCircle θ)‖^2) law :=
    (energy_int x).const_mul _
  have v := ((u.add (energy_int y)).div_const (2:ℝ))
  have g := norm_integral_le_integral_norm (μ := law) (fun θ =>
    a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ)))
  rw [← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at g
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have f (θ : ℝ) : ‖a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ))‖ ≤
      (M^2*‖signal x (unitCircle θ)‖^2+‖signal y (unitCircle θ)‖^2)/2 := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have q := mul_le_mul_of_nonneg_right (h _ (unit_norm θ))
      (mul_nonneg (norm_nonneg (signal x (unitCircle θ))) (norm_nonneg (signal y (unitCircle θ))))
    nlinarith [sq_nonneg (M*‖signal x (unitCircle θ)‖-‖signal y (unitCircle θ)‖)]
  have i := g.trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    v (Filter.Eventually.of_forall f))
  simp only [Pi.add_apply,integral_div,integral_add u (energy_int y),
    integral_const_mul,energy] at i
  linarith

theorem upper (p : Regular a) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a z‖ ≤ M)
    (x : Ray.Space d) (n : ℕ) : ‖op p d n x‖ ≤ M*‖x‖ :=
  bessel h (pairing p x _)

theorem op_diff {b : ℂ → ℂ} (p : Regular a) (q : Regular b)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a z-b z‖ ≤ M)
    (x : Ray.Space d) (n : ℕ) : ‖op p d n x-op q d n x‖ ≤ M*‖x‖ := by
  apply bessel (a := fun z => a z-b z) h
  rw [inner_sub_right,pairing,pairing]
  simp only [sub_mul]
  exact (integral_sub (pairing_int p _ _) (pairing_int q _ _)).symm

#print axioms upper
#print axioms op_diff
end
end Passive.Toeplitz
