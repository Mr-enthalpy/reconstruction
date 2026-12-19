import Passive.OvalLaw

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

abbrev Costs (X : Type) [TopologicalSpace X] := ℕ → C(X × X, ℝ)

def feasible (K : Costs X) (B : ℝ) :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ n, (∫ x, K n x ∂μ.prod μ) ≤ B

def infimum (K : Costs X) := sInf {B | feasible K B}

theorem lower (K : Costs X) {B : ℝ} (h : feasible K B) : infimum K ≤ B := by
  obtain ⟨l,a⟩ := (isCompact_range (K 0).continuous).bddBelow
  apply csInf_le (s := {b | feasible K b}) _ h
  refine ⟨l,?_⟩
  rintro c ⟨μ,i,e⟩
  have f := integral_mono (μ := μ.prod μ) (integrable_const l)
    ((K 0).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun x => a (mem_range_self x))
  simpa using f.trans (e 0)

theorem push {K : Costs X} {J : Costs Y} {B δ : ℝ}
    {f : X → Y} (c : Continuous f)
    (h : ∀ n x, J n (Prod.map f f x) ≤ K n x + δ)
    (b : feasible K B) : feasible J (B+δ) := by
  obtain ⟨μ,p,a⟩ := b
  refine ⟨μ.map f,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,fun n => ?_⟩
  have i : Integrable (K n) (μ.prod μ) :=
    (K n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have m : Continuous (Prod.map f f) := (c.comp continuous_fst).prodMk (c.comp continuous_snd)
  rw [Measure.map_prod_map μ μ c.measurable c.measurable,
    integral_map m.measurable.aemeasurable (J n).continuous.aestronglyMeasurable]
  apply (integral_mono (((J n).continuous.comp m).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (i.add (integrable_const δ)) (h n)).trans
  simp only [Pi.add_apply]
  rw [integral_add i (integrable_const _)]
  simpa using add_le_add (a n) (le_refl δ)

theorem compare_inf {K : Costs X} {J : Costs Y} {B δ : ℝ}
    {f : X → Y} (c : Continuous f)
    (h : ∀ n x, J n (Prod.map f f x) ≤ K n x + δ)
    (b : feasible K B) : infimum J ≤ infimum K + δ := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (s := {a | feasible K a}) ⟨B,b⟩
  intro a ha
  exact sub_le_iff_le_add.mpr (lower J (push c h ha))

#print axioms compare_inf
end
end Passive.Ellipse
