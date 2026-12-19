import Passive.LandenUniform
import Passive.LandenReflect

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set
variable (I : Rim)

/-- Symmetry is enforced by ordered midpoint transport. No uniqueness premise. -/
theorem even_law :
    ∃ μ : Measure I.normal.X, IsProbabilityMeasure μ ∧ μ.map I.flip = μ ∧
      ∀ n, (∫ z, I.normal.K n z ∂μ.prod μ) ≤ I.normal.V := by
  obtain ⟨x,a,i⟩ := quantile_eq I.normal
  let y := I.flip ∘ x ∘ mirror
  have b : Monotone y := fun _ _ h => I.flip_anti (a (mirror_anti h))
  have ey (n : ℕ) : (∫ p, evalPair y n p ∂pairLaw) ≤ I.normal.V := by
    have m := i n
    rw [(pullLaw a n).2] at m
    have eq : uniform.map y = (uniform.map x).map I.flip := by
      rw [show y = I.flip ∘ (x ∘ mirror) from rfl,← Measure.map_map I.flip_cont.measurable
        (a.measurable.comp mirror_anti.measurable),← Measure.map_map a.measurable
        mirror_anti.measurable,mirror_map]
    have d : Measurable (Prod.map I.flip I.flip) :=
      (I.flip_cont.measurable.comp measurable_fst).prodMk
        (I.flip_cont.measurable.comp measurable_snd)
    rw [(pullLaw b n).2,eq,Measure.map_prod_map _ _ I.flip_cont.measurable I.flip_cont.measurable,
      integral_map d.aemeasurable (I.normal.K n).continuous.aestronglyMeasurable]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) m
    exact Filter.Eventually.of_forall fun z => I.flip_K n z.1 z.2
  have h : Bridge I.normal I.normal I.normal := by unfold Bridge; simp [sq]
  choose z e using fun u => interpolate h (x u) (y u)
  have c : Monotone z := fun u v g => (ordered (a g) (b g) (e u) (e v)).1
  refine ⟨uniform.map z,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,?_,?_⟩
  · have eq : I.flip ∘ z = z ∘ mirror := by
      funext u
      apply cayley_inj
      have j : cayley (I.flip (z u)).val ^ 2 = cayley (z (mirror u)).val ^ 2 := by
        rw [I.flip_spec,div_pow,e,e]
        simp only [y,Function.comp_apply,mirror_twice,I.flip_spec]
        have r := cayley_pos (x u)
        have s := cayley_pos (x (mirror u))
        have p : 0 < cayley I.R := zero_lt_one.trans_le (cayley_one ⟨I.pos.le,I.half⟩)
        field_simp
      exact (sq_eq_sq₀ (cayley_pos _).le (cayley_pos _).le).mp j
    rw [Measure.map_map I.flip_cont.measurable c.measurable,eq,← Measure.map_map
      c.measurable mirror_anti.measurable,mirror_map]
  intro n
  rw [← (pullLaw c n).2]
  linarith [mid_cost a b e n,i (2*n),ey (2*n)]

#print axioms even_law
end
end Passive.Ellipse.Rim
