import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic

/-! Independent, potentially different, laws on the columns. -/
namespace Passive.Quantile
noncomputable section
open MeasureTheory Finset Equiv
open scoped ComplexConjugate
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
  (μ : Fin n → Measure Ω) [∀ i, SigmaFinite (μ i)]
  (f : Fin n → Fin n → Ω → ℂ)

def evaluation (x : Fin n → Ω) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun j i => f i j (x i))

private def parity (σ : Perm (Fin n)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

private theorem parity_sq (σ : Perm (Fin n)) : parity σ * parity σ = 1 := by
  unfold parity
  rw [← Int.cast_mul,← Units.val_mul, Int.units_mul_self]
  simp

private def term (σ τ : Perm (Fin n)) (x : Fin n → Ω) :=
  (parity σ * parity τ) * ∏ i, (f i (σ i) (x i) * conj (f i (τ i) (x i)))

omit [MeasurableSpace Ω] in
private theorem expand (x : Fin n → Ω) :
    ((‖(evaluation f x).det‖^2 : ℝ) : ℂ) = ∑ σ, ∑ τ, term f σ τ x := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Matrix.det_apply',map_sum,sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]
  apply sum_congr rfl
  intro τ _
  simp only [term,parity,evaluation,Matrix.of_apply,map_mul,map_intCast,map_prod,prod_mul_distrib]
  ring

theorem diagonal_integral (w : Fin n → Fin n → ℝ)
    (hi : ∀ i j k, Integrable (fun x => f i j x * conj (f i k x)) (μ i))
    (hg : ∀ i j k, (∫ x, f i j x * conj (f i k x) ∂μ i) =
      if j = k then (w i j : ℂ) else 0) :
    (∫ x, ‖(evaluation f x).det‖^2 ∂Measure.pi μ) =
      ∑ σ : Perm (Fin n), ∏ i, w i (σ i) := by
  have ht (σ τ : Perm (Fin n)) : Integrable (term f σ τ) (Measure.pi μ) :=
    (Integrable.fintype_prod (f := fun i x => f i (σ i) x * conj (f i (τ i) x))
      (fun i => hi i _ _)).const_mul _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [expand]
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun τ _ => ht σ τ))]
  apply sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun τ _ => ht σ τ)]
  have int (τ : Perm (Fin n)) :
      (∫ x, term f σ τ x ∂Measure.pi μ) =
        parity σ * parity τ * ∏ i, if σ i = τ i then (w i (σ i) : ℂ) else 0 := by
    unfold term
    rw [integral_const_mul,integral_fin_nat_prod_eq_prod
      (fun i x => f i (σ i) x * conj (f i (τ i) x))]
    simp_rw [hg]
  simp_rw [int]
  rw [sum_eq_single σ]
  · simp [parity_sq,Complex.ofReal_prod]
  · intro τ _ ne
    obtain ⟨i,hi'⟩ := not_forall.mp (mt Perm.ext (Ne.symm ne))
    rw [prod_eq_zero (mem_univ i) (if_neg hi'),mul_zero]
  · simp

#print axioms diagonal_integral
end
end Passive.Quantile
