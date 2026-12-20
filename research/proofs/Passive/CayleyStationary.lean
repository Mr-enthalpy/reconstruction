import Passive.CayleyFixed

/-! A quintic perturbation fixes both endpoints of the prescribed interval.
The two signs force the vanishing of the integrated first variation. -/
namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim) {e : ℝ} (q : I.b ≤ 1/3) (μ : Measure I.X) [IsProbabilityMeasure μ]

include q in
theorem deform_trial (p : Warp.Small e) (h : I.minimizing μ) :
    I.V ≤ I.V + (-e/4)*(∫ z, I.direction z ∂μ.prod μ) + 288*e^2 := by
  let f := I.deform q p
  have c := I.deform_cont q p
  apply lower
  refine ⟨μ.map f,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,fun n => ?_⟩
  have m : Continuous (Prod.map f f) := (c.comp continuous_fst).prodMk (c.comp continuous_snd)
  have i : Integrable (I.K (n+1)) (μ.prod μ) :=
    (I.K _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable I.direction (μ.prod μ) :=
    I.direction_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Measure.map_prod_map μ μ c.measurable c.measurable,
    integral_map m.measurable.aemeasurable (I.K n).continuous.aestronglyMeasurable]
  apply (integral_mono (((I.K n).continuous.comp m).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((i.add (j.const_mul (-e/4))).add (integrable_const (288*e^2)))
    (I.deform_bound q p n)).trans
  have ij : Integrable (fun x => I.K (n+1) x + (-e/4)*I.direction x) (μ.prod μ) :=
    i.add (j.const_mul _)
  simp only [Pi.add_apply]
  rw [integral_add ij (integrable_const _),integral_add i (j.const_mul _),
    integral_const_mul,integral_const,show (μ.prod μ).real univ = 1 by simp [measureReal_def],one_smul]
  exact add_le_add (add_le_add (h _) le_rfl) le_rfl

private theorem variation_le {a b : ℝ}
    (h : ∀ e : ℝ, Warp.Small e → a ≤ a + (-e/4)*b + 288*e^2) : b ≤ 0 := by
  by_contra! p
  let e := min (1/64) (b/2304)
  have t : 0 < e := lt_min (by norm_num) (by positivity)
  have s : Warp.Small e := by rw [Warp.Small,abs_of_pos t]; exact min_le_left ..
  have r : e ≤ b/2304 := min_le_right ..
  linarith [h e s,mul_le_mul_of_nonneg_left r t.le,sq_pos_of_pos t]

include q in
theorem deform_stationary (h : I.minimizing μ) : (∫ z, I.direction z ∂μ.prod μ) = 0 := by
  refine le_antisymm (variation_le (fun _ p => I.deform_trial q μ p h)) (neg_nonpos.mp ?_)
  apply variation_le (a := I.V)
  intro e p
  have m : Warp.Small (-e) := by rwa [Warp.Small,abs_neg]
  linarith [I.deform_trial q μ m h]

#print axioms deform_stationary
end
end Passive.Ellipse.Rim
