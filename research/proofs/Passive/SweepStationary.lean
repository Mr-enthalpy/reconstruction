import Passive.SweepOperator

namespace Passive.Sweep
noncomputable section
open MeasureTheory Real Filter Topology
variable {σ : Measure Phase} [IsProbabilityMeasure σ] {K : KernelFn}

def MassOne (σ : Measure Phase) (p : Field) :=
  ∀ u, (∫ x, p (u,x) ∂σ) = 1

def Stationary (σ : Measure Phase) (K : KernelFn) (p : Field) :=
  MassOne σ p ∧ ∀ u y, p (u,y) = ∫ x, entry K u x y * p (u,x) ∂σ

theorem action {p : Field} (hp : MassOne σ p) (K : KernelFn) (u : Param) (y : Phase) :
    update σ K p (u,y) = ∫ x, entry K u x y * p (u,x) ∂σ := by
  change 1 + (∫ x, (entry K u x y-1)*p (u,x) ∂σ) = _
  simp_rw [sub_mul,one_mul]
  rw [integral_sub (int _ (by unfold entry; fun_prop)) (int _ (by fun_prop)),hp]
  ring

theorem Markov.mass (h : Markov σ K) (p : Field) : MassOne σ (update σ K p) := by
  intro u
  let f := fun y x => (entry K u x y - 1)*p (u,x)
  have cf : Continuous (Function.uncurry f) := by unfold f Function.uncurry entry; fun_prop
  have hf : Integrable (Function.uncurry f) (σ.prod σ) :=
    cf.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ y, 1 + ∫ x, f y x ∂σ ∂σ) = 1
  rw [integral_add (integrable_const _) (int _ (cont σ f cf)),integral_integral_swap hf]
  have e (x) : (∫ y, f y x ∂σ) = 0 := by
    unfold f
    rw [integral_mul_const,integral_sub (int _ (by unfold entry; fun_prop)) (integrable_const _),
      h.row]
    simp
  simp [e]

theorem Markov.bounded (h : Markov σ K) {p : Field} (hp : MassOne σ p)
    (pos : ∀ v, 0 ≤ p v) (u : Param) (y : Phase) :
    1/3 ≤ update σ K p (u,y) ∧ update σ K p (u,y) ≤ 5/3 := by
  rw [action hp]
  have i := int (σ := σ) (fun x => entry K u x y * p (u,x)) (by unfold entry; fun_prop)
  have j := int (σ := σ) (fun x => p (u,x)) (by fun_prop)
  constructor
  · have l := integral_mono (j.const_mul (1/3:ℝ)) i (fun x =>
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h.bound u x y)).1] :
        1/3 ≤ entry K u x y) (pos _))
    rwa [integral_const_mul,hp,mul_one] at l
  · have l := integral_mono i (j.const_mul (5/3:ℝ)) (fun x =>
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h.bound u x y)).2] :
        entry K u x y ≤ 5/3) (pos _))
    rwa [integral_const_mul,hp,mul_one] at l

theorem Markov.solution (h : Markov σ K) :
    ∃ p : Field, Stationary σ K p ∧ (∀ v, 1/3 ≤ p v ∧ p v ≤ 5/3) ∧
      ∀ q, Stationary σ K q → q = p := by
  let p := ContractingWith.fixedPoint _ h.contract
  have fix : update σ K p = p := h.contract.fixedPoint_isFixedPt
  have mass := h.mass p
  rw [fix] at mass
  refine ⟨p,⟨mass,fun u y => (congrArg (fun f : Field => f (u,y)) fix.symm).trans
    (action mass K u y)⟩,?_,?_⟩
  · have pos (n : ℕ) : MassOne σ ((update σ K)^[n] 1) ∧ ∀ v, 0 ≤ ((update σ K)^[n] 1) v := by
      induction n with
      | zero => simp [MassOne]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨h.mass _,fun v => (by norm_num : (0:ℝ) ≤ 1/3).trans
          (h.bounded ih.1 ih.2 v.1 v.2).1⟩
    have pn (v) : 0 ≤ p v := by
      have e : Continuous (fun f : Field => f v) := by fun_prop
      exact ge_of_tendsto' ((e.tendsto p).comp (h.contract.tendsto_iterate_fixedPoint 1))
        fun n => (pos n).2 v
    intro v
    have b := h.bounded mass pn v.1 v.2
    rwa [fix] at b
  · rintro q ⟨m,g⟩
    apply h.contract.fixedPoint_unique
    apply ContinuousMap.ext
    rintro ⟨u,y⟩
    exact (action m K u y).trans (g u y).symm

#print axioms Markov.mass
#print axioms Markov.solution
end
end Passive.Sweep
