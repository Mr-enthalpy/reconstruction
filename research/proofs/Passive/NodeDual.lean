import Passive.Cardinal

namespace Passive.Nodes
noncomputable section
open Leak Arc MeasureTheory Finset Polynomial Real
open scoped ComplexConjugate
variable {n : ℕ} {P : ℂ[X]} {B : ℝ}

theorem poly_eval (hp : P.natDegree < n) (z : ℂ) :
    P.eval z = ∑ i : Fin n, P.coeff i.val * z^i.val := by
  rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]

theorem parseval (hp : P.natDegree < n) :
    (∫ θ, ‖P.eval (unitCircle θ)‖^2 ∂law) = ∑ i : Fin n, ‖P.coeff i.val‖^2 := by
  let f (i j : Fin n) (θ : ℝ) :=
    P.coeff i.val * conj (P.coeff j.val) * (unitCircle θ^i.val * conj (unitCircle θ^j.val))
  have int (i j : Fin n) : Integrable (f i j) law :=
    law_integrable (by unfold f unitCircle; fun_prop)
  have e (θ : ℝ) : ((‖P.eval (unitCircle θ)‖^2:ℝ):ℂ) = ∑ i, ∑ j, f i j θ := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly_eval hp,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul]
    unfold f
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => int i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => int i j)]
  simp only [f,integral_const_mul,circle_pair,Fin.val_inj]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

def realCoeffs (n : ℕ) (P : ℂ[X]) : V n := fun i => (P.coeff i.val).re

theorem dual_energy (hp : P.natDegree < n)
    (hb : ∀ θ, ‖P.eval (unitCircle θ)‖ ≤ B) :
    E (realCoeffs n P) ≤ B^2 := by
  have g : E (realCoeffs n P) ≤ ∑ i : Fin n, ‖P.coeff i.val‖^2 := by
    apply sum_le_sum
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  rw [← parseval hp] at g
  have q := integral_mono_of_nonneg (μ := law)
    (f := fun θ => ‖P.eval (unitCircle θ)‖^2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_const (B^2))
    (Filter.Eventually.of_forall (fun θ => pow_le_pow_left₀ (norm_nonneg _) (hb θ) 2))
  simpa [measureReal_def] using g.trans q

def functional (n : ℕ) (P : ℂ[X]) : V n →ₗ[ℝ] ℝ where
  toFun := dot (realCoeffs n P)
  map_add' x y := by simp [dot,mul_add,sum_add_distrib]
  map_smul' c x := by simp [dot,mul_sum,mul_left_comm]

theorem dual_norm (hp : P.natDegree < n)
    (hb : ∀ θ, ‖P.eval (unitCircle θ)‖ ≤ B) (y : V n) :
    |functional n P y| ≤ B*len y := by
  have b := (norm_nonneg _).trans (hb 0)
  have cs : dot (realCoeffs n P) y ^ 2 ≤ E (realCoeffs n P) * E y :=
    sum_mul_sq_le_sq_mul_sq univ _ _
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg b (pos _)),sq_abs,mul_pow,sq]
  exact cs.trans (mul_le_mul_of_nonneg_right (dual_energy hp hb) (en _))

theorem pair (hp : P.natDegree < n) (t : ℝ) :
    functional n P (Long.powers n t) = (P.eval (-(t:ℂ))).re := by
  rw [poly_eval hp,Complex.re_sum]
  simp only [← Complex.ofReal_neg,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

#print axioms parseval
#print axioms dual_norm
#print axioms pair
end
end Passive.Nodes
