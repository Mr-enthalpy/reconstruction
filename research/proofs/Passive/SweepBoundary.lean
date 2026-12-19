import Passive.SweepSingular
import Passive.SweepMajorant

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate
variable {r : ℂ}

theorem logs_cont (hr : ‖r‖ < 1) (y : ℝ) :
    ContinuousAt (fun t : ℝ => logs (t*phase y) r) 1 := by
  have p {z : ℂ} (h : ‖z‖ < 1) : ‖1-(↑(1:ℝ)*phase y)*z‖ ≠ 0 := by
    rw [Complex.ofReal_one,one_mul,mul_comm (phase y)]
    exact norm_ne_zero_iff.mpr (nonzero h _)
  exact (Real.continuousAt_log (p hr) |>.comp (f := fun t : ℝ => ‖1-(t*phase y)*r‖)
      (by fun_prop : ContinuousAt (fun t : ℝ => ‖1-(t*phase y)*r‖) 1)).add
    (Real.continuousAt_log (p (show ‖conj r‖ < 1 by simpa)) |>.comp (f := fun t : ℝ => ‖1-(t*phase y)*conj r‖)
      (by fun_prop : ContinuousAt (fun t : ℝ => ‖1-(t*phase y)*conj r‖) 1))

theorem radial_tend (y x a : ℝ) (h : 0 < ‖den (phase y) x‖) :
    Tendsto (fun t : ℝ => a * log ‖den (t*phase y) x‖) (𝓝[<] 1)
      (𝓝 (a * log ‖den (phase y) x‖)) := by
  have c : ContinuousAt (fun t : ℝ => ‖den (t*phase y) x‖) 1 := by unfold den; fun_prop
  have j := (Real.continuousAt_log (x := ‖den (↑(1:ℝ)*phase y) x‖)
    (by simpa using h.ne')).comp (f := fun t : ℝ => ‖den (t*phase y) x‖) c
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [Function.comp_def,Complex.ofReal_one,one_mul] using j.tendsto.const_mul a

theorem boundary (hr : ‖r‖ < 1) (y : ℝ) :
    (∫ x, series r x.val * log ‖den (phase y) x.val‖ ∂angles) = logs (phase y) r := by
  let p := fun x : Phase => series r x.val
  let F := fun (t : ℝ) (x : Phase) => p x * log ‖den (t*phase y) x.val‖
  let f := fun x : Phase => p x * log ‖den (phase y) x.val‖
  have cp : Continuous p := (series_cont hr).comp continuous_subtype_val
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cp.continuousOn
  let g := fun x : Phase => log 4 + |log ‖den (phase y) x.val‖|
  have i : Integrable g angles := (integrable_const _).add (singular y).2.abs
  have ev : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  have lim : Tendsto (fun t => ∫ x, F t x ∂angles) (𝓝[<] 1) (𝓝 (∫ x, f x ∂angles)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C*g x) ?meas
      ?dom (i.const_mul C) ?lim
    · exact Eventually.of_forall fun t => (by unfold F den; fun_prop : Measurable (F t)).aestronglyMeasurable
    · filter_upwards [ev] with t ht
      filter_upwards [(singular y).1] with x hx
      unfold F
      rw [norm_mul,Real.norm_eq_abs (log _)]
      exact mul_le_mul (hC x (mem_univ _)) (log_bound (unit_phase y) ht.1.le ht.2.le hx)
        (abs_nonneg _) ((norm_nonneg _).trans (hC x (mem_univ _)))
    · filter_upwards [(singular y).1] with x hx
      exact radial_tend y x.val (p x) hx
  have h : Tendsto (fun t : ℝ => logs (t*phase y) r) (𝓝[<] 1) (𝓝 (logs (phase y) r)) := by
    simpa using (logs_cont hr y).continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  apply tendsto_nhds_unique lim (h.congr' ?_)
  filter_upwards [ev] with t ht
  exact (log_moment (w := t*phase y) (by
    rw [norm_mul,unit_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2) hr).symm

#print axioms boundary
end
end Passive.Sweep
