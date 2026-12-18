import Passive.Peak

namespace Passive.Arc
noncomputable section
open Filter Real Finset Sensor Quantile Rates
open scoped Topology
variable {a b : ℝ} {d j : ℕ → ℕ}

theorem from_peak {y : ℝ} (ab : a < b) (hn : Tendsto (fun i => d i+2) atTop atTop)
    (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (lim : Tendsto (fun i => log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 y)) :
    Tendsto (fun i => log (ratioInt a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 y) := by
  let n := fun i => ((d i+2:ℕ):ℝ)
  have u : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have l : Tendsto (fun i => log 2 / n i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u
  have r : Tendsto (fun i => log (n i) / n i) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u
  have low := lim.sub (l.add (r.const_mul 3))
  rw [mul_zero,add_zero,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low lim ?_ ?_
  · filter_upwards [hj] with i hi
    obtain ⟨hr,hp,hq⟩ := peak_compare ab hi
    have hi' := (log_peak (by omega : 0 < d i+2) hr hp hq).2
    have nz : n i ≠ 0 := by unfold n; positivity
    change _ / (n i)^2 - (log 2 / n i + 3 * (log (n i) / n i)) ≤ _ / (n i)^2
    field_simp
    change log _ - log _ ≤ n i * (log 2 + 3 * log (n i)) at hi'
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · filter_upwards [hj] with i hi
    have h := peak_compare ab hi
    exact div_le_div_of_nonneg_right (log_le_log h.1 h.2.1) (sq_nonneg _)

theorem equation6_peak {y : ℝ} (ab : a < b)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (lim : Tendsto (fun i => log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 y)) :
    Tendsto (fun i => (∑ l ∈ range (j i), log (row (d i) ab 0 l))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 y) := by
  apply equation6 hn (fun i => row_pos (d i) ab 0) (fun i => sorted (d i) ab 0)
    hj _ (from_peak ab hn hj lim)
  filter_upwards [hj] with i hi
  rw [← coefficients,equation8 ab _ hi]

theorem shift_peak_limit {k : ℕ → ℕ} {α B D r : ℝ}
    {ε : ℕ → ℝ} {F : ℝ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ha : 0 < α) (hb : α < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α))
    (peaks : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
        atTop (𝓝 (-F t)))
    (hc : 0 ≤ B) (trial : ∀ t : ℝ, 0 < t → t < 1 →
      F t ≤ F α + D*(t-α) + B*(t-α)^2)
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    HasDerivAt F D α ∧
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(D/(2*α)))) r)) := by
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  apply shift_integral_limit lo ab hi hk hp hd ha hb ratio _ hc trial he er
  intro j t ht hu hj
  apply from_peak ab hn _ (peaks j t ht hu hj)
  filter_upwards [hj.eventually_lt_const hu] with i hi'
  have p := (div_lt_one (by positivity : 0 < ((d i+2:ℕ):ℝ))).mp hi'
  exact_mod_cast p.le

#print axioms equation6_peak
#print axioms shift_peak_limit
end
end Passive.Arc
