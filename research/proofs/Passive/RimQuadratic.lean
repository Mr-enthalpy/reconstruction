import Passive.RimCoefficient
import Passive.RimContinuity

namespace Passive.Sweep.Band
noncomputable section
open Real Filter Topology Set Long Ellipse.Rim
variable (E : Band)

theorem lift_left {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝[<] (E.ratio rightEnd))) :
    ∃ u : ℕ → Param, Approach u ∧ (∀ i, 0 < (u i).val) ∧
      ∀ᶠ i in atTop, E.ratio (u i) = x i := by
  let c : Param := ⟨0,by norm_num,by norm_num⟩
  have l := E.start.symm.trans_lt (E.increasing (show left < c from (by norm_num : (-1:ℝ) < 0)))
  have r := E.increasing (show c < rightEnd from (by norm_num : (0:ℝ) < 1))
  have g (i : ℕ) : ∃ v : Param, 0 < v.val ∧ v.val < 1 ∧
      (x i ∈ Ioo (E.ratio c) (E.ratio rightEnd) → E.ratio v = x i) := by
    by_cases a : x i ∈ Ioo (E.ratio c) (E.ratio rightEnd)
    · obtain ⟨v,b,_⟩ := E.selectArc (l.trans a.1).le
      rw [min_eq_left a.2.le] at b
      exact ⟨v,E.increasing.lt_iff_lt.mp (a.1.trans_eq b.symm),
        E.increasing.lt_iff_lt.mp (b.trans_lt a.2),fun _ => b⟩
    · exact ⟨⟨1/2,by norm_num,by norm_num⟩,by norm_num,by norm_num,fun j => False.elim (a j)⟩
  choose u p q f using g
  obtain ⟨a,b⟩ := tendsto_nhdsWithin_iff.mp h
  have z : ∀ᶠ i in atTop, E.ratio (u i) = x i := by
    filter_upwards [a.eventually_const_lt r,b] with i hi bi
    exact f i ⟨hi,bi⟩
  refine ⟨u,⟨fun i => (p i).le,q,?_⟩,p,z⟩
  exact (E.ratio_cont.isClosedEmbedding E.increasing.injective).tendsto_nhds_iff.mpr
    (a.congr' (z.mono fun _ g => g.symm))

theorem transition :
    Tendsto (fun r => (Q E.a E.b (1/r)-limitValue E.a E.b)/(onset E.a E.b-r)^2)
      (𝓝[<] (onset E.a E.b)) (𝓝 (1/(cayley E.a ^ 2 + cayley E.b ^ 2 - 2))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x h
  rw [← E.ratio_end] at h
  obtain ⟨u,g,p,z⟩ := E.lift_left h
  refine (E.coefficient_limit g).congr' ?_
  filter_upwards [z] with i hi
  rw [E.exponent_value (p i),hi]
  rfl

#print axioms transition
end
end Passive.Sweep.Band

namespace Passive.Long
noncomputable section
open Real Filter Topology Ellipse.Rim

/-- Equation (2) at the left edge of the plateau, in the original length ratio. -/
theorem equation2_quadratic {a b : ℝ} (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) :
    Tendsto (fun r => (Q a b (1/r)-limitValue a b)/(onset a b-r)^2)
      (𝓝[<] (onset a b)) (𝓝 (1/(cayley a ^ 2 + cayley b ^ 2 - 2))) :=
  (⟨a,b,l,h,u⟩ : Sweep.Band).transition

theorem quarter_quadratic :
    Tendsto (fun r => (Q 0 (1/4) (1/r)-limitValue 0 (1/4))/(onset 0 (1/4)-r)^2)
      (𝓝[<] (onset 0 (1/4))) (𝓝 (9/16)) := by
  have h := equation2_quadratic le_rfl (by norm_num : (0:ℝ) < 1/4) le_rfl
  norm_num [cayley] at h ⊢
  exact h

#print axioms equation2_quadratic
#print axioms quarter_quadratic
end
end Passive.Long
