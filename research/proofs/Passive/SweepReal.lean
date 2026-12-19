import Passive.SweepPoint

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Nodes
variable {t : ℝ}

def cross (t : ℝ) (x : Phase) := log ‖phase x.val-t‖

theorem real_sq {z : ℂ} (h : ‖z‖ = 1) (t : ℝ) :
    ‖z-t‖^2 = distSq t z.re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,h]
  simp [distSq,Complex.mul_re,Complex.normSq_ofReal]
  ring

theorem cross_eq (t : ℝ) (x : Phase) :
    cross t x = log (distSq t (cos x.val))/2 := by
  rw [← show (phase x.val).re = cos x.val from Complex.exp_ofReal_mul_I_re _,
    ← real_sq (unit_phase x.val),Real.log_pow]
  unfold cross
  push_cast
  ring

theorem cross_cont (ht : 0 ≤ t) (hi : t ≤ 1/4) : Continuous (cross t) := by
  rw [show cross t = fun x => log (distSq t (cos x.val))/2 from funext (cross_eq t)]
  have d : Continuous (fun x : Phase => distSq t (cos x.val)) := by unfold distSq; fun_prop
  exact (d.log (fun x => (dist_pos ht hi (cos_le_one _)).ne')).div_const _

theorem cross_zero (ht : 0 ≤ t) (hi : t ≤ 1/4) : (∫ x, cross t x ∂angles) = 0 := by
  have h : ‖(t:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]; linarith
  have e (x : Phase) : cross t x = log ‖den t x.val‖ / 2 := by
    rw [cross_eq,show den t x.val = ((distSq t (cos x.val):ℝ):ℂ) by
      unfold den distSq; push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (dist_pos ht hi (cos_le_one _))]
  simp_rw [e]
  rw [integral_div,log_mean h,zero_div]

def chartRe (x : ℝ) := (chart x).re

theorem chartRe_meas : Measurable chartRe := by
  change Measurable (fun x : ℝ => (1-x^2)/(1+x^2))
  fun_prop

theorem project_pair (p : Sweep.Profile) :
    p.pair.map chartRe = p.lawP.map proj := by
  have m : Measurable proj := by unfold proj; fun_prop
  ext S h
  rw [Measure.map_apply chartRe_meas h]
  haveI := Measure.isProbabilityMeasure_map (μ := p.lawP) m.aemeasurable
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,p.mapped m h]
  exact p.project S h

theorem chart_line (p : Sweep.Profile) (t : ℝ) :
    logPot p.pair chart (axis t) = ∫ x, p.val x * cross t x ∂angles := by
  let g := fun x => log (distSq t (-x))/2
  have m : Measurable g := by unfold g distSq; fun_prop
  have e (x : ℝ) : log ‖axis t-chart x‖ = g (chartRe x) := by
    rw [norm_sub_rev,axis,← Complex.ofReal_neg,← show (2:ℝ) * log ‖chart x-↑(-t)‖ / 2 =
      log ‖chart x-↑(-t)‖ by ring]
    have j := Real.log_pow ‖chart x-↑(-t)‖ 2
    rw [real_sq (Nodes.on_circle x)] at j
    rw [Nat.cast_ofNat] at j
    rw [← j,show distSq (-t) (chart x).re = distSq t (-chartRe x) by unfold distSq chartRe; ring]
  unfold logPot
  simp_rw [e]
  rw [← integral_map chartRe_meas.aemeasurable (m.aestronglyMeasurable (μ := p.pair.map chartRe)),
    project_pair,integral_map (by unfold proj; fun_prop : Measurable proj).aemeasurable
      m.aestronglyMeasurable,Profile.integral]
  simp only [cross_eq,g,proj,neg_neg]

#print axioms cross_zero
#print axioms chart_line
end
end Passive.Sweep
