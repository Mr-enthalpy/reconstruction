import Passive.OvalSplit

namespace Passive.Ellipse.Segment
noncomputable section
open Charge MeasureTheory Arc
open Real (arccos exp)
variable {e : ℝ} (I : Segment e)

def project (x : Angle) : I.X := ⟨point I.a I.b x.val,inside I.ab x.val⟩
def back (x : I.X) : Angle :=
  ⟨arccos ((2*x.val-(I.a+I.b))/(I.b-I.a)),Real.arccos_nonneg _,
    (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩

@[fun_prop] theorem project_cont : Continuous I.project := by unfold project point; fun_prop
@[fun_prop] theorem back_cont : Continuous I.back := by unfold back; fun_prop

theorem project_back (x : I.X) : I.project (I.back x) = x := by
  have d := sub_pos.mpr I.ab
  let y := (2*x.val-(I.a+I.b))/(I.b-I.a)
  have lo : -1 ≤ y := (le_div_iff₀ d).mpr (by linarith [x.property.1])
  have hi : y ≤ 1 := (div_le_iff₀ d).mpr (by linarith [x.property.2])
  apply Subtype.ext
  change point I.a I.b (arccos y) = x.val
  rw [point,Real.cos_arccos lo hi]
  unfold y
  field_simp
  ring

def innerLaw (ρ : ProbabilityMeasure Angle) := (ρ : Measure Angle).map I.project

instance prob (ρ : ProbabilityMeasure Angle) : IsProbabilityMeasure (I.innerLaw ρ) :=
  Measure.isProbabilityMeasure_map I.project_cont.measurable.aemeasurable

theorem lift_law (μ : Measure I.X) [IsProbabilityMeasure μ] :
    ∃ ρ : ProbabilityMeasure Angle, I.innerLaw ρ = μ := by
  refine ⟨⟨μ.map I.back,Measure.isProbabilityMeasure_map I.back_cont.measurable.aemeasurable⟩,?_⟩
  change (μ.map I.back).map I.project = μ
  rw [Measure.map_map I.project_cont.measurable I.back_cont.measurable,
    show I.project ∘ I.back = id from funext I.project_back,Measure.map_id]

variable (ρ ν : ProbabilityMeasure Angle)

theorem inner_part (n : ℕ) :
    part (arcX I.a I.b) (arcX I.a I.b) n (ρ,ρ) = I.raw (I.innerLaw ρ) n := by
  have c : Continuous (Prod.map I.project I.project) :=
    (I.project_cont.comp continuous_fst).prodMk (I.project_cont.comp continuous_snd)
  rw [part,ProbabilityMeasure.toMeasure_prod,raw,innerLaw,
    Measure.map_prod_map _ _ I.project_cont.measurable I.project_cont.measurable,
    integral_map c.measurable.aemeasurable (kernel I.negative I.negative n).continuous.aestronglyMeasurable]
  rfl

theorem outer_part (n : ℕ) :
    part (Oval.outer e) (Oval.outer e) n (ν,ν) = exterior e ν n := by
  rw [part,ProbabilityMeasure.toMeasure_prod]; rfl

theorem cross_part {n : ℕ} (hn : exp (-(n:ℝ)) ≤ 1/4) :
    part (arcX I.a I.b) (Oval.outer e) n (ρ,ν) = I.coupling (I.innerLaw ρ) ν := by
  let f := fun z : I.X × Angle => cross e z.1.val z.2
  have c : Continuous f := by
    have g (j : ℕ) := continuous_P e (j+1)
    have a : Continuous (fun z : I.X × Angle =>
        ∑' j : ℕ, P e z.1.val (j+1)*co (j+1) z.2/(j+1:ℕ)) :=
      continuous_tsum (fun j => by fun_prop)
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 65/256) (by norm_num)).mul_left 2)
        (fun j z => cross_bound (I.range z.1.property) z.2 j)
    exact a.congr fun z => (cross_tail (I.range z.1.property) z.2).tsum_eq
  have g : Continuous (Prod.map I.project (id : Angle → Angle)) :=
    (I.project_cont.comp continuous_fst).prodMk continuous_snd
  have d : (I.innerLaw ρ).prod (ν : Measure Angle) =
      ((ρ : Measure Angle).prod ν).map (Prod.map I.project id) := by
    simpa only [Measure.map_id,innerLaw] using Measure.map_prod_map (ρ : Measure Angle)
      (ν : Measure Angle) I.project_cont.measurable measurable_id
  rw [part,ProbabilityMeasure.toMeasure_prod,coupling,d,integral_map g.measurable.aemeasurable
    c.aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have k := Oval.separated I.low.left I.ab (by linarith [I.high.right]) I.low.lo
    (by linarith [I.low.hi]) z.1 z.2
  change cap n (arcX I.a I.b z.1) (Oval.outer e z.2) = cross e (point I.a I.b z.1.val) z.2
  rw [cap,max_eq_right (by linarith [I.low.hi]),cross]
  have v : Oval.stretch e (w z.2) = -Oval.outer e z.2 := by
    change Oval.stretch e (-arcY z.2) = -Oval.stretch e (arcY z.2)
    rw [Oval.stretch,Oval.stretch,map_neg]; ring
  rw [v]
  change -Real.log ‖-(point I.a I.b z.1.val : ℂ)-_‖ = _
  rw [show -(point I.a I.b z.1.val:ℂ)-Oval.outer e z.2 =
    -Oval.outer e z.2-point I.a I.b z.1.val by ring]

#print axioms inner_part
#print axioms cross_part
#print axioms lift_law
end
end Passive.Ellipse.Segment
