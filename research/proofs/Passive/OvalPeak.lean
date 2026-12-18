import Passive.OvalVolume
import Passive.PeakLimit

namespace Passive.Oval
open Arc Topology
noncomputable section
open MeasureTheory Real Finset Sensor Principal Quantile Filter
variable {n d j : ℕ} {a b η : ℝ}

def maximumProduct (a b η : ℝ) (n j : ℕ) :=
  ⨆ t : Fin n → ℝ, pairs (fun i =>
    (if i ∈ initial n j then Arc.segment a b else (curve η)) (t i))

theorem ratio_pos (ab : a < b) (hj : j ≤ d+2) : 0 < ratio a b η (d+2) j := by
  have h := (bounds (pos_spectrum d ab η) (sorted_spectrum d ab η) hj).1
  rw [← Quantile.coefficients,equation8_oval ab η hj] at h
  exact pos_of_mul_pos_right ((prod_pos fun i _ => pos_spectrum d ab η i).trans_le h)
    (Nat.cast_nonneg _)

theorem compare (hl : 0 ≤ η) (hu : η ≤ 1) (ab : a < b) (hj : j ≤ d+2) :
    0 < ratio a b η (d+2) j ∧
    ratio a b η (d+2) j ≤ maximumProduct a b η (d+2) j ∧
    maximumProduct a b η (d+2) j ≤ ((d+2).factorial : ℝ) *
      (2*((d+2:ℕ):ℝ))^(d+2) * ((d+2).factorial * 2^(d+2) * ratio a b η (d+2) j) := by
  let S := initial (d+2) j
  let f := fun t : Fin (d+2) → ℝ =>
    pairs (fun i => (if i ∈ S then Arc.segment a b else (curve η)) (t i))
  have ub : BddAbove (Set.range f) :=
    ⟨_, Set.forall_mem_range.mpr (peak_bound_oval ab η S)⟩
  have lo : mixed law (Arc.segment a b) (curve η) S ≤ maximumProduct a b η (d+2) j := by
    have hn (t) : 0 ≤ f t := prod_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
    have m := integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin (d+2) => law))
      (f := f) (Eventually.of_forall hn) (integrable_const (maximumProduct a b η (d+2) j))
      (Eventually.of_forall (fun t => le_ciSup ub t))
    simpa [integral_const,measureReal_def] using m
  let D := mixed law (Arc.segment a b) (curve η) (∅ : Finset (Fin (d+2)))
  have g := volume_bounds (d+2) a b hl hu
  have one : 1 ≤ D := (show (1:ℝ) ≤ (d+2).factorial by
    exact_mod_cast Nat.factorial_pos _).trans g.1
  have eq : mixed law (Arc.segment a b) (curve η) S =
      D * ratio a b η (d+2) j := (mul_div_cancel₀ _ (zero_lt_one.trans_le one).ne').symm
  have p := ratio_pos (η := η) ab hj
  refine ⟨p,?_,?_⟩
  · rw [eq] at lo
    exact (le_mul_of_one_le_left p.le one).trans lo
  · apply (ciSup_le (peak_bound_oval ab η S)).trans
    rw [eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g.2 p.le) (by positivity)

theorem log_peak {n : ℕ} {P R : ℝ} (hn : 0 < n) (hr : 0 < R) (lo : R ≤ P)
    (hi : P ≤ (n.factorial:ℝ) * (2*(n:ℝ))^n * (n.factorial * 2^n * R)) :
    0 ≤ log P - log R ∧ log P - log R ≤ (n:ℝ)*(2*log 2 + 3*log n) := by
  have h : 0 < (n:ℝ) := by positivity
  have fac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have f := log_le_log fac (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at f
  have u := log_le_log (hr.trans_le lo) hi
  rw [log_mul (by positivity) (by positivity),log_mul fac.ne' (by positivity),
    log_pow,log_mul (by norm_num) h.ne',log_mul (by positivity) hr.ne',
    log_mul fac.ne' (by positivity), log_pow] at u
  exact ⟨sub_nonneg.mpr (log_le_log hr lo),by linarith⟩

variable {D J : ℕ → ℕ}
theorem from_peak {y : ℝ} (hl : 0 ≤ η) (hu : η ≤ 1) (ab : a < b) (hn : Tendsto (fun i => D i+2) atTop atTop)
    (hj : ∀ᶠ i in atTop, J i ≤ D i+2)
    (lim : Tendsto (fun i => log (maximumProduct a b η (D i+2) (J i))/((D i+2:ℕ):ℝ)^2)
      atTop (𝓝 y)) :
    Tendsto (fun i => log (ratio a b η (D i+2) (J i))/((D i+2:ℕ):ℝ)^2)
      atTop (𝓝 y) := by
  let n := fun i => ((D i+2:ℕ):ℝ)
  have u : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have l : Tendsto (fun i => 2*log 2 / n i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u
  have r : Tendsto (fun i => log (n i) / n i) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u
  have low := lim.sub (l.add (r.const_mul 3))
  rw [mul_zero,add_zero,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low lim ?_ ?_
  · filter_upwards [hj] with i hi
    obtain ⟨hr,hp,hq⟩ := compare hl hu ab hi
    have hi' := (log_peak (by omega : 0 < D i+2) hr hp hq).2
    have nz : n i ≠ 0 := by unfold n; positivity
    change _ / (n i)^2 - (2*log 2 / n i + 3 * (log (n i) / n i)) ≤ _ / (n i)^2
    field_simp
    change log _ - log _ ≤ n i * (2*log 2 + 3 * log (n i)) at hi'
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · filter_upwards [hj] with i hi
    have h := compare hl hu ab hi
    exact div_le_div_of_nonneg_right (log_le_log h.1 h.2.1) (sq_nonneg _)

theorem equation6_peak {y : ℝ} (hl : 0 ≤ η) (hu : η ≤ 1) (ab : a < b)
    (hn : Tendsto (fun i => D i+2) atTop atTop) (hj : ∀ᶠ i in atTop, J i ≤ D i+2)
    (lim : Tendsto (fun i => log (maximumProduct a b η (D i+2) (J i))/((D i+2:ℕ):ℝ)^2)
      atTop (𝓝 y)) :
    Tendsto (fun i => (∑ l ∈ range (J i), log (spectrum (D i) ab η l))/((D i+2:ℕ):ℝ)^2)
      atTop (𝓝 y) := by
  apply equation6 hn (fun i => pos_spectrum (D i) ab η) (fun i => sorted_spectrum (D i) ab η)
    hj _ (from_peak hl hu ab hn hj lim)
  filter_upwards [hj] with i hi
  rw [← Quantile.coefficients,equation8_oval ab η hi]

#print axioms compare
#print axioms equation6_peak
end
end Passive.Oval
