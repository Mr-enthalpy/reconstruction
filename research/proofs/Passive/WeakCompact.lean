import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Compactness for the two probability laws of a constrained configuration.
No metrizability of the space of measures is required. -/
namespace Passive.Charge
noncomputable section
open MeasureTheory Filter Topology CompactlySupported CompactlySupportedContinuousMap
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem weak_compact : CompactSpace (ProbabilityMeasure X) := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U _
  let val (f : C_c(X, ℝ)) (μ : ProbabilityMeasure X) := ∫ x, f x ∂(μ : Measure X)
  have bd (f : C_c(X, ℝ)) :
      ∃ a : ℝ, Tendsto (val f) (U : Filter _) (𝓝 a) := by
    obtain ⟨c,hc⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
    have b (μ : ProbabilityMeasure X) : val f μ ∈ Set.Icc (-c) c := by
      have t := norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
        (f := fun x => f x) (C := c) (Eventually.of_forall fun x => hc _ ⟨x,rfl⟩)
      simpa [val,Real.norm_eq_abs,abs_le,Set.mem_Icc,measureReal_def] using t
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -c) (b := c)).ultrafilter_le_nhds
      (U.map (val f)) (by
        rw [le_principal_iff,Ultrafilter.coe_map,Filter.mem_map]
        exact Eventually.of_forall b)
    exact ⟨a,ha⟩
  choose I lim using bd
  have int (f : C_c(X, ℝ)) (μ : ProbabilityMeasure X) :
      Integrable f (μ : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let L : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := I
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (lim (f+g))
        refine ((lim f).add (lim g)).congr' (Eventually.of_forall fun μ => ?_)
        exact (integral_add (int f μ) (int g μ)).symm
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (lim (c • f))
        refine ((lim f).const_mul c).congr' (Eventually.of_forall fun μ => ?_)
        exact (integral_const_mul c (fun x => f x)).symm }
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L (by
    intro f hf
    exact ge_of_tendsto (lim f) (Eventually.of_forall fun μ =>
      integral_nonneg (μ := (μ : Measure X)) (fun x => hf x)))
  let ν := RealRMK.rieszMeasure P
  have conv (f : C_c(X, ℝ)) :
      Tendsto (val f) (U : Filter _) (𝓝 (∫ x, f x ∂ν)) := by
    rw [RealRMK.integral_rieszMeasure]
    exact lim f
  have total : ν Set.univ = 1 := by
    let one : C_c(X, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
    have c : (∫ x, (1 : ℝ) ∂ν) = 1 :=
      tendsto_nhds_unique (conv one)
        (by simp [val,one,measureReal_def])
    simp [measureReal_def] at c
    have ne : ν Set.univ ≠ ⊤ := by
      intro top
      simp [top] at c
    rw [← ENNReal.ofReal_toReal ne,c,ENNReal.ofReal_one]
  let p : ProbabilityMeasure X := ⟨ν,⟨total⟩⟩
  refine ⟨p,Set.mem_univ _,?_⟩
  change Tendsto (fun μ => μ) (U : Filter _) (𝓝 p)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact conv ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩

#print axioms weak_compact
end
end Passive.Charge
