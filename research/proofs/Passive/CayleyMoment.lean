import Passive.CayleyPath

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory Warp
variable (I : Rim) {e : ℝ}

def peak (μ : Measure I.X) := ∫ x, cayley x.val ∂μ
def minimizing (μ : Measure I.X) := ∀ n, I.costμ μ n ≤ I.V

theorem peak_range (μ : Measure I.X) [IsProbabilityMeasure μ] :
    1 ≤ I.peak μ ∧ I.peak μ ≤ cayley I.b := by
  have j : Integrable (fun x : I.X => cayley x.val) μ :=
    I.C_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have l := integral_mono (integrable_const (1:ℝ)) j (fun x => cayley_one (box x))
  have u := integral_mono j (integrable_const (cayley I.b)) (fun x =>
    (cayley_le (box x) ⟨I.lo.trans I.ab.le,I.hi⟩).mpr x.property.2)
  simpa [peak,measureReal_def] using And.intro l u

theorem warp_trial (q : I.b ≤ 1/3) (p : Warp.Small e)
    (μ : Measure I.X) [IsProbabilityMeasure μ] (h : I.minimizing μ) :
    (I.warp q p).V ≤ I.V + (-2*e)*I.peak μ ^ 2 + 288*e^2 := by
  let f := I.send q p
  have c := I.send_cont q p
  apply lower
  refine ⟨μ.map f,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,fun n => ?_⟩
  have m : Continuous (Prod.map f f) := (c.comp continuous_fst).prodMk (c.comp continuous_snd)
  let G := fun z : I.X × I.X => cayley z.1.val*cayley z.2.val
  have b (z : I.X × I.X) : (I.warp q p).K n (Prod.map f f z) ≤
      I.K (n+1) z + (-2*e)*G z + 288*e^2 := by
    obtain ⟨x,y⟩ := z
    have l (s : I.X) : cayley (f s).val = Warp.cubic e (cayley s.val) :=
      (spec p (box s).1 (s.property.2.trans q)).2
    rw [Prod.map_apply,to_costD,to_costD,distR,distR,coord (box (f x)) (box (f y)),
      coord (box x) (box y),l,l]
    exact payoff p (coordinate (box x).1 (x.property.2.trans q))
      (coordinate (box y).1 (y.property.2.trans q)) n
  have i : Integrable (I.K (n+1)) (μ.prod μ) :=
    (I.K _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable G (μ.prod μ) :=
    ((I.C_cont.comp continuous_fst).mul
      (I.C_cont.comp continuous_snd)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Measure.map_prod_map μ μ c.measurable c.measurable,
    integral_map m.measurable.aemeasurable ((I.warp q p).K n).continuous.aestronglyMeasurable]
  apply (integral_mono ((((I.warp q p).K n).continuous.comp m).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((i.add (j.const_mul (-2*e))).add (integrable_const (288*e^2))) b).trans
  have ij : Integrable (fun x => I.K (n+1) x + (-2*e)*G x) (μ.prod μ) := i.add (j.const_mul _)
  have v : (∫ z, G z ∂μ.prod μ) = I.peak μ ^ 2 := by
    rw [sq]
    exact integral_prod_mul (fun x : I.X => cayley x.val) (fun x : I.X => cayley x.val)
  simp only [Pi.add_apply]
  rw [integral_add ij (integrable_const _),integral_add i (j.const_mul _),
    integral_const_mul,v,integral_const,show (μ.prod μ).real univ = 1 by simp [measureReal_def],one_smul]
  exact add_le_add (add_le_add (h _) le_rfl) le_rfl

#print axioms warp_trial
end
end Passive.Ellipse.Rim
