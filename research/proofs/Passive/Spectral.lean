import Passive.Smoothing
import Mathlib.Algebra.Polynomial.Coeff

namespace Passive.Quantile
noncomputable section
open Finset Filter Polynomial
open scoped Topology

def generating (L : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∏ i ∈ range n, (1 + C (L i) * X)

theorem coefficients (u : ℕ → ℝ) (n j : ℕ) :
    (generating u n).coeff j = coef u n j := by
  unfold generating coef
  simp_rw [add_comm (1 : ℝ[X])]
  rw [prod_add,finset_sum_coeff,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [prod_const_one,mul_one,prod_mul_distrib,← map_prod,prod_const,
    coeff_C_mul_X_pow]
  by_cases h : j = s.card
  · simp [h]
  · simp [h,Ne.symm h]

/-- Transfer the mixed integral ratio to the derivative of the energy and
the individual spectral quantile. The determinant and analytic inputs are
explicit, including which coefficient of the generating polynomial is used. -/
theorem from_integrals {L V : ℕ → ℕ → ℝ} {n k : ℕ → ℕ} {a D B : ℝ} {F : ℝ → ℝ}
    (hn : Tendsto n atTop atTop)
    (pos : ∀ i j, 0 < L i j) (order : ∀ i, Antitone (L i))
    (eight : ∀ i j, j ≤ n i →
      (generating (L i) (n i)).coeff j = ((n i).choose j : ℝ)*V i j)
    (asym : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => Real.log (V i (j i))/(n i : ℝ)^2) atTop (𝓝 (-F t)))
    (ha : 0 < a) (hb : a < 1)
    (hk : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 a))
    (hc : 0 ≤ B)
    (trial : ∀ t : ℝ, 0 < t → t < 1 → F t ≤ F a + D*(t-a) + B*(t-a)^2) :
    HasDerivAt F D a ∧
    Tendsto (fun i => -Real.log (L i (k i)) / (2*(k i : ℝ))) atTop (𝓝 (D/(2*a))) := by
  have six : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => (∑ l ∈ range (j i), Real.log (L i l))/(n i : ℝ)^2)
        atTop (𝓝 (-F t)) := by
    intro j t ht hu hj
    have h : ∀ᶠ i in atTop, j i ≤ n i := by
      filter_upwards [hn.eventually (eventually_gt_atTop 0),hj.eventually_lt_const hu] with i hi hi'
      have p : (0:ℝ) < n i := by positivity
      have r := (div_lt_one p).mp hi'
      exact_mod_cast r.le
    apply equation6 (V := fun i => V i (j i)) hn pos order h _ (asym j t ht hu hj)
    filter_upwards [h] with i hi
    rw [← coefficients,eight i (j i) hi]
  exact equation7 hn pos order six ha hb hk hc trial

#print axioms coefficients
#print axioms from_integrals
end
end Passive.Quantile
