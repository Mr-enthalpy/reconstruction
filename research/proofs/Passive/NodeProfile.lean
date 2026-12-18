import Passive.NodeCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Passive.Nodes
noncomputable section
open Real MeasureTheory
variable {ι : Type} [Fintype ι] {v : ι → ℂ} {L C D : ℝ} {z : ℂ} {f : ℝ → ℝ}

/-- Mass inside the disk of radius 2 exp(-2u), in units of one sample. -/
structure Profile (C : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  box : ∀ u, 0 < u → 0 ≤ f u ∧ f u ≤ C * exp (-u)

def reference (n : ℕ) (f : ℝ → ℝ) := (n:ℝ)*log 2 - 2*(∫ u in Set.Ioi 0, f u)

theorem Profile.int (p : Profile C f) : IntegrableOn f (Set.Ioi 0) := by
  apply Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C) p.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (p.box u hu).1]
  exact (p.box u hu).2

theorem tail (p : Profile C f) (hl : 0 ≤ L) :
    0 ≤ (∫ u in Set.Ioi L, f u) ∧ (∫ u in Set.Ioi L, f u) ≤ C*exp (-L) := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (p.box u (hl.trans_lt hu)).1
  have r := setIntegral_mono_on (p.int.mono_set (Set.Ioi_subset_Ioi hl))
    ((integrableOn_exp_neg_Ioi L).const_mul C) measurableSet_Ioi
    (fun u hu => (p.box u (hl.trans_lt hu)).2)
  rwa [integral_const_mul,integral_exp_neg_Ioi] at r

theorem error_integral {g : ℝ → ℝ} (hl : 0 ≤ L)
    (hf : IntegrableOn f (Set.Ioc 0 L)) (hg : IntegrableOn g (Set.Ioc 0 L))
    (h : ∀ u ∈ Set.Ioc 0 L, |g u-f u| ≤ D) :
    |(∫ u in Set.Ioc 0 L, g u) - ∫ u in Set.Ioc 0 L, f u| ≤ L*D := by
  rw [← integral_sub hg hf]
  have q := setIntegral_mono_on (hg.sub hf).norm
    (integrableOn_const (C := D) measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun u hu => by simpa using h u hu)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simpa [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal hl] using q

theorem comparison (hl : 0 ≤ L) (hv : ∀ i, ‖z-v i‖ ≤ 2) (p : Profile C f)
    (h : ∀ u ∈ Set.Ioc 0 L, |count v z u-f u| ≤ D) :
    |potential (radius L) v z - reference (Fintype.card ι) f| ≤
      2*(L*D+C*exp (-L)) := by
  obtain ⟨int,e⟩ := integral_count hl hv
  have f₁ := p.int.mono_set (Set.Ioc_subset_Ioi_self (b := L))
  have f₂ := p.int.mono_set (Set.Ioi_subset_Ioi hl)
  have g := error_integral hl f₁ int h
  have w := tail p hl
  have dis : Disjoint (Set.Ioc 0 L) (Set.Ioi L) :=
    Set.disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv
  have q := setIntegral_union dis measurableSet_Ioi f₁ f₂
  rw [Set.Ioc_union_Ioi_eq_Ioi hl] at q
  rw [e,reference,q]
  rw [abs_le] at g ⊢
  constructor <;> linarith [w.1,w.2]

#print axioms comparison
end
end Passive.Nodes
