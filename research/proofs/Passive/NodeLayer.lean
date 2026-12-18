import Passive.NodeDisks
import Mathlib.MeasureTheory.Integral.Layercake

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Filter
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℂ} {C : ℝ} {z : ℂ}

def logPot (μ : Measure ℝ) (g : ℝ → ℂ) (z : ℂ) :=
  ∫ x, log ‖z-g x‖ ∂μ

theorem monotone_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℂ) (z : ℂ) :
    Antitone (masses μ g z) := by
  intro x y h
  have l : radius y ≤ radius x := (log_le_log_iff (rpos _) (rpos _)).mp (by
    rw [rlog,rlog]; linarith)
  exact measureReal_mono (show disk g z (radius y) ⊆ disk g z (radius x) from
    fun _ hw => le_trans hw l)

theorem no_hit (p : Profile C (masses μ g z)) : ∀ᵐ x ∂μ, 0 < ‖z-g x‖ := by
  have h : μ.real {x | ¬ 0 < ‖z-g x‖} ≤ 0 := by
    have lim := tendsto_exp_neg_atTop_nhds_zero.const_mul C
    rw [mul_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    apply le_trans _ (p.box u hu).2
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    exact (le_of_not_gt hx).trans (rpos u).le
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h measureReal_nonneg) |>.resolve_right
    (measure_ne_top μ _)

theorem layer (p : Profile C (masses μ g z)) (mg : Measurable g)
    (box : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    Integrable (fun x => log ‖z-g x‖) μ ∧
    logPot μ g z = log 2 - 2*(∫ u in Ioi 0, masses μ g z u) := by
  let f := fun x => (log 2 - log ‖z-g x‖)/2
  have mf : Measurable f := by unfold f; fun_prop
  have nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [no_hit p,box] with x h hx
    exact div_nonneg (sub_nonneg.mpr (log_le_log h
      ((norm_sub_le _ _).trans (by linarith)))) (by norm_num)
  have eq (u : ℝ) : μ {x | u ≤ f x} = μ (disk g z (radius u)) := by
    apply measure_congr
    filter_upwards [no_hit p] with x h
    apply propext
    change u ≤ f x ↔ ‖z-g x‖ ≤ radius u
    rw [← log_le_log_iff h (rpos u),rlog]
    unfold f
    constructor <;> intro w <;> linarith
  have int : Integrable f μ := by
    refine ⟨mf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal nn,lintegral_eq_lintegral_meas_le μ nn mf.aemeasurable]
    simp_rw [eq]
    have w := p.int.lintegral_lt_top
    simpa [masses,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using w
  have e : (∫ x, f x ∂μ) = ∫ u in Ioi 0, masses μ g z u := by
    rw [int.integral_eq_integral_meas_le nn]
    simp_rw [measureReal_def,eq]
    rfl
  have id : (fun x => log ‖z-g x‖) = fun x => log 2 - 2*f x := by
    funext x
    unfold f
    ring
  rw [logPot,id,integral_sub (integrable_const _) (int.const_mul 2),
    integral_const_mul,e]
  exact ⟨(integrable_const _).sub (int.const_mul 2),by simp⟩

#print axioms no_hit
#print axioms layer
end
end Passive.Nodes
