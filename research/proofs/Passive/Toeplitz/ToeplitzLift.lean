import Passive.Toeplitz.ToeplitzAverage

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc
open scoped ComplexConjugate
variable {z : ℂ} {B L : ℝ} {f : ℂ → ℝ} {m : ℕ}

structure Phase (f : ℂ → ℝ) (B L : ℝ) : Prop where
  cont : Continuous (fun θ => f (unitCircle θ))
  size : ∀ z : ℂ, ‖z‖ = 1 → |f z| ≤ B
  lip : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → |f z-f w| ≤ L*‖z-w‖

def lift (m : ℕ) (f : ℂ → ℝ) : ℂ[X] :=
  ∑ j : Fin (2^m), C (∫ θ, (f (unitCircle θ):ℂ) * (mask m).coeff j.val *
    (conj (unitCircle θ))^j.val ∂law) * X^j.val

theorem lift_degree (m : ℕ) (f : ℂ → ℝ) : (lift m f).natDegree ≤ 2^m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact i.isLt.le)

theorem Phase.eval (a : Phase f B L) (z : ℂ) (m : ℕ) :
    (lift m f).eval z = ∫ θ, (f (unitCircle θ):ℂ)*kernel m z θ ∂law := by
  let g (j : Fin (2^m)) (θ : ℝ) := (f (unitCircle θ):ℂ) * (mask m).coeff j.val *
    (conj (unitCircle θ))^j.val * z^j.val
  have h (j) : Integrable (g j) law := by
    apply law_integrable
    have e := a.cont
    have v : Continuous unitCircle := by unfold unitCircle;fun_prop
    have r : Continuous (fun θ => conj (unitCircle θ)^j.val) := by fun_prop
    exact (((Complex.continuous_ofReal.comp e).mul continuous_const).mul r).mul continuous_const
  have e (θ : ℝ) : (f (unitCircle θ):ℂ)*kernel m z θ = ∑ j, g j θ := by
    rw [kernel,Nodes.poly_eval (mask_degree m),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold rotate g
    rw [mul_pow]
    ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => h i)]
  simp only [lift,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,g,integral_mul_const]

theorem Phase.norm (a : Phase f B L) (p : ‖z‖ = 1) (m : ℕ) :
    ‖(lift m f).eval z‖ ≤ B*(m+1) := by
  have bp := (abs_nonneg _).trans (a.size z p)
  rw [a.eval]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (avg_norm p m) bp)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((law_integrable (kernel_cont m z)).norm.const_mul _)
  exact Filter.Eventually.of_forall fun θ => by
    dsimp only
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (a.size _ (unit_norm θ)) (norm_nonneg _)

theorem gap (z : ℂ) (θ : ℝ) : ‖1-rotate z θ‖ = ‖unitCircle θ-z‖ := by
  have v : unitCircle θ * conj (unitCircle θ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm];simp
  rw [← mul_one ‖unitCircle θ-z‖,← show ‖conj (unitCircle θ)‖ = 1 by rw [Complex.norm_conj,unit_norm],
    ← norm_mul,sub_mul,v,rotate]

theorem Phase.error (a : Phase f B L) (p : ‖z‖ = 1) (n : 64*L^2 ≤ (2:ℝ)^m) (θ : ℝ) :
    |(f (unitCircle θ)-f z)*(kernel m z θ).re| ≤ (1/8)*(kernel m z θ).re+1/8 := by
  have h := a.lip _ _ (unit_norm θ) p
  have v := localization (rotate_norm p θ) m
  rw [gap] at v
  have k := nonnegative p m θ
  have j : |f (unitCircle θ)-f z| ≤ 1/8+2*L^2*‖unitCircle θ-z‖^2 := by
    nlinarith [sq_nonneg (L*‖unitCircle θ-z‖-1/4)]
  have l : 2*L^2*(4/2^m) ≤ (1:ℝ)/8 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < 2^m)];linarith
  rw [abs_mul,abs_of_nonneg k]
  apply (mul_le_mul_of_nonneg_right j k).trans
  change (kernel m z θ).re * _ ≤ _ at v
  linarith [(mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*L^2)).trans l]

theorem Phase.approx (a : Phase f B L) (p : ‖z‖ = 1) (n : 64*L^2 ≤ (2:ℝ)^m) :
    |((lift m f).eval z).re - f z| ≤ 1/4 := by
  have r : Continuous (fun θ => (kernel m z θ).re) :=
    Complex.continuous_re.comp (kernel_cont m z)
  have g := (Complex.continuous_ofReal.comp a.cont).mul (kernel_cont m z)
  have b := integral_re (law_integrable g)
  change (∫ θ, ((f (unitCircle θ):ℂ)*kernel m z θ).re ∂law) =
    (∫ θ, (f (unitCircle θ):ℂ)*kernel m z θ ∂law).re at b
  simp only [Complex.re_ofReal_mul,← a.eval] at b
  have e : (∫ θ, (f (unitCircle θ)-f z)*(kernel m z θ).re ∂law) =
      ((lift m f).eval z).re - f z := by
    simp_rw [sub_mul]
    rw [integral_sub (circle_int (a.cont.mul r)) (circle_int (continuous_const.mul r)),
      b,integral_const_mul,avg_real,mul_one]
  rw [← e,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have u := circle_int ((continuous_const (y := (1:ℝ)/8)).mul r)
  have d := u.add (integrable_const (μ := law) ((1:ℝ)/8))
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    d (Filter.Eventually.of_forall fun θ => by
      dsimp only
      rw [Real.norm_eq_abs]
      exact a.error p n θ))
  simp only [Pi.add_apply,integral_add u (integrable_const _),integral_const_mul,avg_real]
  norm_num [measureReal_def]

#print axioms Phase.approx
#print axioms Phase.norm
#print axioms Phase.error
end
end Passive.Toeplitz
