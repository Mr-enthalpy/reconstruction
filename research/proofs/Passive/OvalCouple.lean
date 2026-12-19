import Passive.OvalRim
import Passive.NodeLaw

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set Nodes

abbrev U := ↥(Ioo (0:ℝ) 1)
def uniform : Measure U := Measure.comap Subtype.val (volume : Measure ℝ)

instance : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform,comap_subtype_coe_apply measurableSet_Ioo]
    rw [image_univ,Subtype.range_coe,volume_Ioo]
    simp

theorem uniform_cdf {r : ℝ} (hr : r ≤ 1) :
    uniform {u | u.val ≤ r} = ENNReal.ofReal r := by
  rw [uniform,comap_subtype_coe_apply measurableSet_Ioo]
  have l : Ioo 0 r ⊆ Subtype.val '' {u : U | u.val ≤ r} :=
    fun x h => ⟨⟨x,h.1,h.2.trans_le hr⟩,h.2.le,rfl⟩
  have t : Subtype.val '' {u : U | u.val ≤ r} ⊆ Ioc 0 r := by
    rintro _ ⟨u,p,rfl⟩
    exact ⟨u.property.1,p⟩
  apply le_antisymm
  · simpa [volume_Ioc] using measure_mono (μ := (volume : Measure ℝ)) t
  simpa [volume_Ioo] using measure_mono (μ := (volume : Measure ℝ)) l

theorem couple {I : Rim} (μ : Measure I.X) [IsProbabilityMeasure μ] :
    ∃ q : U → I.X, Monotone q ∧ uniform.map q = μ := by
  let ν := μ.map (Subtype.val : I.X → ℝ)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    measurable_subtype_coe.aemeasurable
  have box : ∀ᵐ x ∂ν, x ∈ Icc I.a I.b :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x => x.property)
  let q : U → I.X := fun u => ⟨quantile ν u.val,
    in_interval box (quantile_spec ν u.property.1 u.property.2).2.2⟩
  have spec (u : U) (x : I.X) : q u ≤ x ↔ u.val ≤ μ.real (Iic x) := by
    have eq : μ.real (Iic x) = ν.real (Iic x.val) := by
      rw [measureReal_def,measureReal_def,show ν = μ.map (Subtype.val : I.X → ℝ) from rfl,
        Measure.map_apply measurable_subtype_coe measurableSet_Iic]
      rfl
    rw [eq]
    obtain ⟨_,h,_⟩ := quantile_spec ν u.property.1 u.property.2
    constructor
    · exact fun e => h.trans (measureReal_mono (Iic_subset_Iic.mpr e))
    intro e
    by_contra! hn
    have bd : BddBelow {z | u.val ≤ ν.real (Iic z)} := by
      refine ⟨I.a,fun y hy => le_of_not_gt fun hy' => ?_⟩
      have nul : ν (Iic y) = 0 := measure_mono_null
        (fun z hz (hz' : z ∈ Icc I.a I.b) => hy'.not_ge (hz'.1.trans hz)) (ae_iff.mp box)
      change u.val ≤ ν.real (Iic y) at hy
      simp [measureReal_def,nul,u.property.1.not_ge] at hy
    exact hn.not_ge (csInf_le bd e)
  have mon : Monotone q := fun u v h => (spec u _).mpr
    (le_trans h ((spec v _).mp le_rfl))
  refine ⟨q,mon,Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply mon.measurable measurableSet_Iic,
    show q ⁻¹' Iic x = {u | u.val ≤ μ.real (Iic x)} by ext u; exact spec u x,
    uniform_cdf (by simpa [measureReal_def] using
      measureReal_mono (μ := μ) (subset_univ (Iic x))),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms couple
end
end Passive.Ellipse.Rim
