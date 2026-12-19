import Passive.OvalSym
import Passive.OvalTangent

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Threshold Rim Flow MeasureTheory
variable (F : Family) {e : ℝ}

def average (μ : Measure F.initial.X) :=
  ∫ z, score F.l z.1.val z.2.val ∂μ.prod μ

def optimal (μ : Measure F.initial.X) :=
  ∀ n, (∫ z, F.initial.K n z ∂μ.prod μ) ≤ F.initial.V

theorem competitor (p : Flow.Small e) {μ : Measure F.initial.X} [IsProbabilityMeasure μ]
    (h : F.optimal μ) :
    (F.path p).V ≤ F.initial.V + e*F.average μ + 52*e^2 := by
  let f := F.transport p
  have c := F.transport_cont p
  apply lower
  refine ⟨μ.map f,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,fun n => ?_⟩
  have m : Continuous (Prod.map f f) := (c.comp continuous_fst).prodMk (c.comp continuous_snd)
  let G := fun z : F.initial.X × F.initial.X => score F.l z.1.val z.2.val
  have w (z : F.initial.X × F.initial.X) : 1-z.1.val*z.2.val ≠ 0 :=
    (sep (box z.1).1 (box z.1).2 (box z.2).1 (box z.2).2).ne'
  have u : Continuous G := by
    unfold G score A B
    fun_prop (disch := exact w)
  have i : Integrable (F.initial.K (n+1)) (μ.prod μ) :=
    (F.initial.K _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable G (μ.prod μ) := u.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Measure.map_prod_map μ μ c.measurable c.measurable,
    integral_map m.measurable.aemeasurable ((F.path p).K n).continuous.aestronglyMeasurable]
  apply (integral_mono ((((F.path p).K n).continuous.comp m).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((i.add (j.const_mul e)).add (integrable_const (52*e^2)))
    (fun z => Flow.kernel p F.gainBox (F.site z.1) (F.site z.2) n)).trans
  have ij : Integrable (fun x => F.initial.K (n+1) x + e * G x) (μ.prod μ) := i.add (j.const_mul e)
  simp only [Pi.add_apply]
  rw [integral_add ij (integrable_const _),integral_add i (j.const_mul e),
    integral_const_mul,integral_const,show (μ.prod μ).real univ = 1 by simp [measureReal_def],one_smul]
  exact add_le_add (add_le_add (h _) le_rfl) le_rfl

theorem squeeze28 (p : Flow.Small e) {μ : Measure F.initial.X} [IsProbabilityMeasure μ]
    (h : F.optimal μ) :
    |(F.path p).V-F.initial.V-e*F.average μ| ≤ 52*e^2 := by
  have q : Flow.Small (-e) := by rwa [Flow.Small,abs_neg]
  rw [abs_le]
  constructor <;> linarith [F.competitor p h,F.competitor q h,F.symmetric p q]

#print axioms competitor
#print axioms squeeze28
end
end Passive.Ellipse.Family
