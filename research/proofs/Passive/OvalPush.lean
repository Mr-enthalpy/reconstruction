import Passive.OvalCouple
import Passive.OvalAttain

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set
variable {I : Rim}

abbrev pairLaw := uniform.prod uniform
def evalPair (q : U → I.X) (n : ℕ) (p : U × U) := I.K n (q p.1,q p.2)

theorem pullLaw {q : U → I.X} (m : Monotone q) (n : ℕ) :
    Integrable (evalPair q n) pairLaw ∧
    (∫ p, evalPair q n p ∂pairLaw) = ∫ z, I.K n z ∂(uniform.map q).prod (uniform.map q) := by
  have c := m.measurable
  have d : Measurable (Prod.map q q) :=
    (c.comp measurable_fst).prodMk (c.comp measurable_snd)
  have i : Integrable (I.K n) (pairLaw.map (Prod.map q q)) :=
    (I.K n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨i.comp_measurable d,?_⟩
  rw [Measure.map_prod_map uniform uniform c c,
    integral_map d.aemeasurable (I.K n).continuous.aestronglyMeasurable]
  rfl

theorem quantile_eq (I : Rim) :
    ∃ q : U → I.X, Monotone q ∧ ∀ n, (∫ p, evalPair q n p ∂pairLaw) ≤ I.V := by
  obtain ⟨μ,h,e⟩ := I.equilibrium
  obtain ⟨q,m,rfl⟩ := couple μ
  refine ⟨q,m,fun n => ?_⟩
  rw [(pullLaw m n).2]
  exact e n

#print axioms quantile_eq
end
end Passive.Ellipse.Rim
