import Passive.OvalInterlace
import Passive.Saturation

namespace Passive.Ellipse.Segment
noncomputable section
open Filter Topology Real Quantile Rates
variable {e : ℝ} (I : Segment e) {d k : ℕ → ℕ} {M : ℕ}

theorem reference (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hm : 2 ≤ M) :
    Rate k (fun i => Oval.spectrum (M*k i) I.ab e (k i)) (exp (-(2*infimum I.oval))) := by
  have p : 0 < M := by omega
  have u : 1/(M:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hn := tendsto_atTop_mono (fun i => (Long.size (k i) p).le) hk
  have j := I.spectral_plateau hn (by positivity) u (Long.ref_ratio hk hp p)
  apply noise (fun i => Oval.pos_spectrum _ _ _ _)
  refine (j.const_mul 2).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [rate]
  ring

theorem uniform_rate (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ᶠ i in atTop, 2*k i ≤ d i) :
    Rate k (fun i => Oval.spectrum (d i) I.ab e (k i)) (exp (-(2*infimum I.oval))) := by
  let q := exp (-(2*infimum I.oval))
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  obtain ⟨M,hm,hq⟩ := ((eventually_ge_atTop 2).and
    (f.eventually_lt_const (show 0 < q from exp_pos _))).exists
  have tail : Rate k (fun i => ((1/4:ℝ)^M)^(k i)) ((1/4:ℝ)^M) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have p := hp i
    dsimp only
    rw [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ (by positivity),rpow_one]
  have up := addition hk (I.reference hk hp hm) tail
    (fun i => (Oval.pos_spectrum _ _ _ _).le) (fun i => by positivity)
  rw [max_eq_left hq.le] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (I.reference hk hp (le_refl 2)) up ?_ ?_
  · filter_upwards [hd] with i h
    exact Real.rpow_le_rpow (Oval.pos_spectrum _ _ _ _).le
      (Oval.increment I (by omega) (Nat.add_le_add_right h 2)).1 (by positivity)
  · filter_upwards [hd] with i h
    apply Real.rpow_le_rpow (Oval.pos_spectrum _ _ _ _).le _ (by positivity)
    rcases le_total (d i) (M*k i) with a|a
    · exact (Oval.increment I (by omega) (Nat.add_le_add_right a 2)).1.trans
        (le_add_of_nonneg_right (by positivity))
    · have g := (Oval.increment I (Long.size (k i) (by omega : 0 < M))
        (Nat.add_le_add_right a 2)).2
      have j : (4*(1/2:ℝ)^(M*k i+2))^2 = ((1/4:ℝ)^M)^(k i) := by
        rw [pow_add,← pow_mul,show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul,
          mul_comm 2,pow_mul (1/2:ℝ) (M*k i)]
        ring
      rwa [j] at g

theorem uniform_spectral (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ᶠ i in atTop, 2*k i ≤ d i) :
    Tendsto (fun i => I.rate (d i) (k i)) atTop (𝓝 (infimum I.oval)) := by
  have g := (logarithm (I.uniform_rate hk hp hd) (fun _ => Oval.pos_spectrum _ _ _ _)).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [rate]
  ring

theorem zero_plateau (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 0)) :
    Tendsto (fun i => I.rate (d i) (k i)) atTop (𝓝 (infimum I.oval)) := by
  apply I.uniform_spectral hk hp
  filter_upwards [Long.longer hp hk h (by decide : 0 < 2) (by positivity)] with i j
  exact Nat.le_of_add_le_add_right j

#print axioms uniform_rate
#print axioms uniform_spectral
#print axioms zero_plateau
end
end Passive.Ellipse.Segment
