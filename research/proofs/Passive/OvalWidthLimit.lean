import Passive.OvalWidth

namespace Passive.Ellipse.Segment
noncomputable section
open Filter Topology Real Quantile Rates
variable {e t : ℝ} (I : Segment e) {k d : ℕ → ℕ} {M : ℕ}

theorem positive_width (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (l : 0 < t) (u : t ≤ 1/2)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Rate k (fun i => I.traceWidth (k i) (d i+2)) (exp (-infimum I.oval)) := by
  obtain ⟨v,p,r⟩ := Arc.ratio_bound hp l h
  have g := I.spectral_plateau (tendsto_atTop_mono (fun i => (hd i).le) hk) l u h
  apply Rates.spectrum hk hp (fun _ => Oval.pos_spectrum _ _ _ _) g
    (by norm_num : (0:ℝ) < 1/4) p
  intro i
  have q := I.width_bounds (hd i)
  refine ⟨by linarith [q.1],q.2.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (r i) (sqrt_nonneg _)

theorem fixed_width (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hm : 2 ≤ M) :
    Rate k (fun i => I.traceWidth (k i) (M*k i+2)) (exp (-infimum I.oval)) := by
  have p : 0 < M := by omega
  exact I.positive_width hk hp (fun i => Long.size (k i) p) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)) (Long.ref_ratio hk hp p)

theorem uniform_width (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ᶠ i in atTop, 2*k i ≤ d i) :
    Rate k (fun i => I.traceWidth (k i) (d i+2)) (exp (-infimum I.oval)) := by
  let q := exp (-infimum I.oval)
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨M,hm,hq⟩ := ((eventually_ge_atTop 2).and
    (f.eventually_lt_const (show 0 < q from exp_pos _))).exists
  have tail : Rate k (fun i => ((1/2:ℝ)^M)^(k i)) ((1/2:ℝ)^M) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have p := hp i
    dsimp only
    rw [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ (by positivity),rpow_one]
  have low := Rates.product (constant hk (by norm_num : (0:ℝ) < 1/4)) (I.fixed_width hk hp (le_refl 2))
    (fun _ => by norm_num) (fun i => I.width_nn _ _)
  have high := Rates.product (constant hk (by norm_num : (0:ℝ) < 4)) (I.fixed_width hk hp hm)
    (fun _ => by norm_num) (fun i => I.width_nn _ _)
  have up := addition hk high tail (fun i => mul_nonneg (by norm_num) (I.width_nn _ _))
    (fun i => by positivity)
  rw [one_mul,max_eq_left hq.le] at up
  rw [one_mul] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [hd] with i h
    apply Real.rpow_le_rpow (mul_nonneg (by norm_num) (I.width_nn _ _)) _ (by positivity)
    linarith [I.width_cut (by omega) (Nat.add_le_add_right h 2) (k i)]
  · filter_upwards with i
    apply Real.rpow_le_rpow (I.width_nn _ _) _ (by positivity)
    rcases le_total (d i) (M*k i) with a|a
    · exact (I.width_cut (by omega) (Nat.add_le_add_right a 2) _).trans
        (le_add_of_nonneg_right (by positivity))
    · have g := I.width_extend (by omega) (Nat.add_le_add_right a 2) (k i)
      rw [pow_add,pow_mul] at g
      linarith [I.width_nn (k i) (M*k i+2)]

#print axioms positive_width
#print axioms uniform_width
end
end Passive.Ellipse.Segment
