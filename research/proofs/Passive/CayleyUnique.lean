import Passive.CayleyMoment

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem peak_le (a : I.a = 0) (q : I.b ≤ 1/3)
    {μ ν : Measure I.X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : I.minimizing μ) (j : I.minimizing ν) : I.peak μ ≤ I.peak ν := by
  by_contra! g
  have v := (I.peak_range ν).1
  have r : 0 < I.peak μ ^ 2-I.peak ν ^ 2 := by nlinarith
  let e := min (1/64) ((I.peak μ ^ 2-I.peak ν ^ 2)/576)
  have t : 0 < e := lt_min (by norm_num) (by positivity)
  have p : Warp.Small e := by rw [Warp.Small,abs_of_pos t]; exact min_le_left ..
  have u : Warp.Small (-e) := by rwa [Warp.Small,abs_neg]
  have m := mid_energy (I.warp_bridge a q p u)
  have s : e ≤ (I.peak μ ^ 2-I.peak ν ^ 2)/576 := min_le_right ..
  linarith [I.warp_trial q p μ h,I.warp_trial q u ν j,
    mul_le_mul_of_nonneg_left s t.le,sq_pos_of_pos t]

def chosen : Measure I.X := I.equilibrium.choose

instance chosen_prob : IsProbabilityMeasure I.chosen := I.equilibrium.choose_spec.1

theorem chosen_min : I.minimizing I.chosen := I.equilibrium.choose_spec.2

def peakVal := I.peak I.chosen

theorem peak_unique (a : I.a = 0) (q : I.b ≤ 1/3)
    {μ : Measure I.X} [IsProbabilityMeasure μ] (h : I.minimizing μ) :
    I.peak μ = I.peakVal :=
  le_antisymm (I.peak_le a q h I.chosen_min) (I.peak_le a q I.chosen_min h)

theorem flip_min {μ : Measure I.normal.X} [IsProbabilityMeasure μ]
    (h : I.normal.minimizing μ) : I.normal.minimizing (μ.map I.flip) := by
  intro n
  have c : Continuous (Prod.map I.flip I.flip) :=
    (I.flip_cont.comp continuous_fst).prodMk (I.flip_cont.comp continuous_snd)
  refine le_trans (le_of_eq ?_) (h n)
  rw [costμ,costμ,Measure.map_prod_map μ μ I.flip_cont.measurable I.flip_cont.measurable,
    integral_map c.measurable.aemeasurable (I.normal.K n).continuous.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => I.flip_K n z.1 z.2)

#print axioms peak_unique
end
end Passive.Ellipse.Rim
