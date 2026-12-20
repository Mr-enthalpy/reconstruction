import Passive.Toeplitz.ToeplitzBound

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc
open scoped ComplexConjugate
variable {d N : ℕ} {a b : ℂ → ℂ} {H δ : ℝ}

theorem test_bound (p : Regular a) (x y : Ray.Space d)
    (eq : ∀ z : ℂ, ‖z‖ = 1 → signal y z = b z * signal x z)
    (size : ∀ z : ℂ, ‖z‖ = 1 → ‖b z‖ ≤ H)
    (lower : ∀ z : ℂ, ‖z‖ = 1 → δ ≤ (a z*conj (b z)).re) :
    δ * ‖x‖ ≤ H * ‖op p d d x‖ := by
  have hp := (norm_nonneg _).trans (size _ norm_one)
  have norm : ‖y‖ ≤ H * ‖x‖ := by
    apply bessel (a := b) size
    rw [inner_self_eq_norm_sq_to_K]
    simp_rw [← eq _ (unit_norm _), Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal,energy]
    simp
  have r := pairing_int p x y
  have e := integral_re r
  change (∫ θ, (a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ))).re ∂law)
    = (∫ θ, a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ)) ∂law).re at e
  have step (θ : ℝ) : δ * ‖signal x (unitCircle θ)‖^2 ≤
      (a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ))).re := by
    generalize h : unitCircle θ = z
    have hz := h ▸ unit_norm θ
    rw [eq _ hz,map_mul,show a z*signal x z*(conj (b z)*conj (signal x z)) =
      a z*conj (b z)*(signal x z*conj (signal x z)) by ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (lower z hz) (sq_nonneg _)
  have ri : Integrable (fun θ => (a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ))).re) law := r.re
  have i := integral_mono ((energy_int x).const_mul δ) ri step
  rw [integral_const_mul,energy,e,← pairing p] at i
  have c := i.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right norm (norm_nonneg _))))
  by_cases z : x = 0
  · simp [z]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  linarith

theorem left_test (x : Ray.Space d) (p : ℂ[X]) (l : N < d)
    (deg : p.natDegree ≤ N) (h : ∀ i : Fin d, d-N ≤ i.val → x i = 0) :
    ∃ y : Ray.Space d, ∀ z : ℂ, signal y z = p.eval z * signal x z := by
  have r := poly_degree x (by omega : 0 < d-N) h
  have u := (natDegree_mul_le : (p*poly x).natDegree ≤ p.natDegree+(poly x).natDegree)
  have e : (p*poly x).natDegree < d := by omega
  refine ⟨WithLp.toLp 2 (fun i : Fin d => (p*poly x).coeff i.val),fun z => ?_⟩
  rw [← eval_poly x,← eval_mul,Nodes.poly_eval e]
  rfl

#print axioms test_bound
#print axioms left_test
end
end Passive.Toeplitz
