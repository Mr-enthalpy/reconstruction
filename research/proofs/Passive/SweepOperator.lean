import Passive.NodeContact
import Mathlib.Topology.MetricSpace.Contracting

/-! Center the transition against the reference probability. This lets
the contraction act on an unrestricted space of continuous functions. -/
namespace Passive.Sweep
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped NNReal

abbrev Param := Icc (-1:ℝ) 1
abbrev Phase := Icc (0:ℝ) π
abbrev Field := C(Param × Phase, ℝ)
abbrev KernelFn := C((Param × Phase) × Phase, ℝ)

def entry (K : KernelFn) (u : Param) (x y : Phase) := K ((u,x),y)

structure Markov (σ : Measure Phase) (K : KernelFn) : Prop where
  row : ∀ u x, (∫ y, entry K u x y ∂σ) = 1
  bound : ∀ u x y, |entry K u x y - 1| ≤ 2/3

variable {σ : Measure Phase} [IsProbabilityMeasure σ] {K : KernelFn}

theorem cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (σ : Measure Phase) [IsProbabilityMeasure σ] (f : X → Phase → ℝ)
    (hf : Continuous (Function.uncurry f)) : Continuous fun p => ∫ x, f p x ∂σ := by
  simpa using continuous_parametric_integral_of_continuous (μ := σ) hf isCompact_univ

def update (σ : Measure Phase) [IsProbabilityMeasure σ] (K : KernelFn) (p : Field) : Field where
  toFun v := 1 + ∫ x, (entry K v.1 x v.2 - 1) * p (v.1,x) ∂σ
  continuous_toFun := continuous_const.add (cont σ (fun (v : Param × Phase) x =>
    (entry K v.1 x v.2 - 1) * p (v.1,x)) (by unfold Function.uncurry entry; fun_prop))

theorem int (f : Phase → ℝ) (h : Continuous f) : Integrable f σ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Markov.contract (h : Markov σ K) : ContractingWith (2/3 : ℝ≥0) (update σ K) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  norm_num only [NNReal.coe_div,NNReal.coe_ofNat]
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ 2/3*dist p q)).mpr
  intro v
  let g := fun x => entry K v.1 x v.2 - 1
  have i (p : Field) : Integrable (fun x => g x * p (v.1,x)) σ :=
    int _ (by unfold g entry; fun_prop)
  change dist (1 + ∫ x, g x * p (v.1,x) ∂σ) (1 + ∫ x, g x * q (v.1,x) ∂σ) ≤ _
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← integral_sub (i p) (i q)]
  have e := norm_integral_le_of_norm_le_const (μ := σ)
    (f := fun x => g x * p (v.1,x) - g x * q (v.1,x)) (C := 2/3*dist p q) (by
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,← dist_eq_norm]
      exact mul_le_mul (h.bound _ _ _) (ContinuousMap.dist_apply_le_dist _)
        dist_nonneg (by norm_num))
  simpa [measureReal_def] using e

#print axioms Markov.contract
end
end Passive.Sweep
