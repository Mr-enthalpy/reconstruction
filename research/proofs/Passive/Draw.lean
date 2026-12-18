import Passive.Empirical
import Mathlib.Probability.Independence.Basic

namespace Passive.Charge
noncomputable section
open MeasureTheory Finset Quantile ProbabilityTheory
variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def joint (μ : Fin n → ProbabilityMeasure X) :=
  Measure.pi (fun i => (μ i : Measure X))

instance prob_joint (μ : Fin n → ProbabilityMeasure X) : IsProbabilityMeasure (joint μ) := by
  unfold joint
  infer_instance

theorem expect_pair (μ : Fin n → ProbabilityMeasure X) (x y : C(X, ℂ))
    {i j : Fin n} (h : i ≠ j) (m : ℕ) :
    (∫ t, cap m (x (t i)) (y (t j)) ∂joint μ) = part x y m (μ i,μ j) := by
  let d := fun i => (μ i : Measure X)
  have H := (iIndepFun_pi (μ := d) (X := fun _ => (id : X → X))
    (fun _ => measurable_id.aemeasurable)).indepFun h
  have mp := (indepFun_iff_map_prod_eq_prod_map_map
    (measurePreserving_eval d i).measurable.aemeasurable
    (measurePreserving_eval d j).measurable.aemeasurable).mp H
  rw [(measurePreserving_eval d i).map_eq,(measurePreserving_eval d j).map_eq] at mp
  change (∫ t, kernel x y m (t i,t j) ∂Measure.pi d) =
    ∫ r, kernel x y m r ∂(d i).prod (d j)
  rw [← mp,integral_map (by fun_prop) (kernel x y m).continuous.aestronglyMeasurable]

set_option maxHeartbeats 700000 in
theorem draw (μ : Fin n → ProbabilityMeasure X) (z : Fin n → C(X, ℂ)) (m : ℕ) :
    ∃ t : Fin n → X, score m (fun i => z i (t i)) ≤
      (∑ i, ∑ j, part (z i) (z j) m (μ i,μ j)) - ∑ i, part (z i) (z i) m (μ i,μ i) := by
  let f (i j : Fin n) (t : Fin n → X) := 2 * cap m (z j (t j)) (z i (t i))
  have hf (i j) : Integrable (f i j) (joint μ) := by
    change Integrable (fun t : Fin n → X => 2 * kernel (z j) (z i) m (t j,t i)) (joint μ)
    exact (continuous_const.mul ((kernel (z j) (z i) m).continuous.comp
      ((continuous_apply j).prodMk (continuous_apply i)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h i := integrable_finset_sum (Ioi i) (fun j _ => hf i j)
  obtain ⟨t,ht⟩ := exists_le_integral (integrable_finset_sum univ (fun i _ => h i))
  refine ⟨t,ht.trans (le_of_eq ?_)⟩
  rw [← twice (fun i j => part (z i) (z j) m (μ i,μ j))
    (fun i j => part_rev (z j) (z i) m (μ j) (μ i)),
    integral_finset_sum _ (fun i _ => h i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j hj
  unfold f
  rw [integral_const_mul,expect_pair μ _ _ (ne_of_gt (mem_Ioi.mp hj))]

#print axioms draw
end
end Passive.Charge
