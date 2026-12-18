import Passive.NodeIdentity

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Filter
variable {C h L : ℝ} {f g : ℝ → ℝ}

theorem Profile.split (p : Profile C f) (l : 0 ≤ L) :
    (∫ u in Ioi 0, f u) = (∫ u in Ioc 0 L, f u) + ∫ u in Ioi L, f u := by
  have dis : Disjoint (Ioc 0 L) (Ioi L) :=
    Set.disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv
  have q := setIntegral_union dis measurableSet_Ioi
    (p.int.mono_set Ioc_subset_Ioi_self) (p.int.mono_set (Ioi_subset_Ioi l))
  rwa [Ioc_union_Ioi_eq_Ioi l] at q

theorem Profile.short (p : Profile C f) (hc : 0 ≤ C) (hh : 0 ≤ h) :
    (∫ u in Ioc 0 h, f u) ≤ h*C := by
  have e := setIntegral_mono_on (p.int.mono_set (Ioc_subset_Ioi_self (b := h)))
    (integrableOn_const (C := C) measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun u hu => (p.box u hu.1).2.trans
      (mul_le_of_le_one_right hc (exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le))))
  simpa [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal hh] using e

theorem shift_integral (p : Profile C f) (q : Profile C g) (hc : 0 ≤ C)
    (hh : 0 ≤ h) (hl : h ≤ L) (bd : ∀ u ∈ Ioc h L, f u ≤ g (u-h)) :
    (∫ u in Ioi 0, f u) ≤ (∫ u in Ioi 0, g u) + h*C + C*exp (-L) := by
  have int : IntegrableOn (fun u => g (u-h)) (Ioc h L) := by
    apply Integrable.mono' (integrableOn_const (C := C) measure_Ioc_lt_top.ne)
      (q.meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have e := q.box _ (sub_pos.mpr hu.1)
    change ‖g (u-h)‖ ≤ C
    rw [Real.norm_eq_abs,abs_of_nonneg e.1]
    exact e.2.trans (mul_le_of_le_one_right hc (exp_le_one_iff.mpr (by linarith [hu.1])))
  have m := setIntegral_mono_on (p.int.mono_set (Ioc_subset_Ioi_self.trans
    (Ioi_subset_Ioi hh))) int measurableSet_Ioc bd
  rw [← intervalIntegral.integral_of_le hl (f := fun u => g (u-h)),
    intervalIntegral.integral_comp_sub_right,sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hl)] at m
  have e : (∫ u in Ioc 0 L, f u) = (∫ u in Ioc 0 h, f u) + ∫ u in Ioc h L, f u := by
    have dis : Disjoint (Ioc 0 h) (Ioc h L) :=
      Set.disjoint_left.mpr fun _ u v => (not_lt.mpr u.2) v.1
    have z := setIntegral_union dis measurableSet_Ioc (p.int.mono_set Ioc_subset_Ioi_self)
      (p.int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hh)))
    rwa [Ioc_union_Ioc_eq_Ioc hh hl] at z
  rw [p.split (hh.trans hl),e,q.split (sub_nonneg.mpr hl)]
  linarith [p.short hc hh,(tail p (hh.trans hl)).2,(tail q (sub_nonneg.mpr hl)).1]

#print axioms shift_integral
end
end Passive.Nodes
