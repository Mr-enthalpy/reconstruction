import Passive.OvalRim

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set
variable (I : Rim)

/-- Attain all clipped bounds with the same probability. -/
theorem equilibrium : feasible I.K I.V := by
  letI : CompactSpace (ProbabilityMeasure I.X) := Charge.weak_compact
  let E (m : ℕ) (p : ProbabilityMeasure I.X) :=
    ∫ z, I.K m z ∂(p.prod p : Measure (I.X × I.X))
  have cont (m : ℕ) : Continuous (E m) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact (I.K m))).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  let s (m : ℕ) := {p | E m p ≤ I.V}
  have c (m) : IsClosed (s m) := isClosed_le (cont m) continuous_const
  have d (m) : s (m+1) ⊆ s m := by
    intro p hp
    change E m p ≤ I.V
    refine le_trans (b := E (m+1) p) ?_ hp
    apply integral_mono ((I.K m).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((I.K (m+1)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))
    intro z
    simp only [K,costs,ContinuousMap.coe_mk,cut]
    apply neg_le_neg
    apply log_le_log ((exp_pos _).trans_le (le_max_left ..))
    exact max_le_max (exp_le_exp.mpr (neg_le_neg (by push_cast; linarith))) le_rfl
  obtain ⟨B,h⟩ := I.finite
  have non (m) : (s m).Nonempty := by
    obtain ⟨μ,i,ok⟩ := h
    obtain ⟨p,_,e⟩ := (isCompact_univ (X := ProbabilityMeasure I.X)).exists_isMinOn
      ⟨(⟨μ,i⟩ : ProbabilityMeasure I.X),mem_univ _⟩ (cont m).continuousOn
    refine ⟨p,le_csInf (s := {b | feasible I.K b}) ⟨B,μ,i,ok⟩ ?_⟩
    rintro b ⟨ν,j,f⟩
    refine (e (mem_univ (⟨ν,j⟩ : ProbabilityMeasure I.X))).trans ?_
    unfold E
    rw [ProbabilityMeasure.toMeasure_prod]
    exact f m
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s d non (c 0).isCompact c
  refine ⟨p,inferInstance,fun m => ?_⟩
  have k : E m p ≤ I.V := mem_iInter.mp hp m
  unfold E at k
  rwa [ProbabilityMeasure.toMeasure_prod] at k

#print axioms equilibrium
end
end Passive.Ellipse.Rim
