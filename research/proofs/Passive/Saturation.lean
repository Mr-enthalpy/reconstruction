import Passive.LongWidth

namespace Passive.Long
noncomputable section
open Filter Topology Real Quantile Arc Sensor Rates
variable {a b t r : ℝ} {d k n : ℕ → ℕ} {M : ℕ}

def sufficient (a b : ℝ) (M : ℕ) :=
  1 < M ∧ (1/4:ℝ)^M ≤ exp (-Exterior.endpoint a b)

theorem exists_cut (a b : ℝ) : ∃ M, sufficient a b M := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)
  obtain ⟨M,hm,he⟩ := ((eventually_gt_atTop 1).and
    (h.eventually_lt_const (exp_pos (-Exterior.endpoint a b)))).exists
  exact ⟨M,hm,he.le⟩

theorem tail_rate (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (M : ℕ) :
    Rate k (fun i => 2*(1/4:ℝ)^(M*k i+2)) ((1/4:ℝ)^M) := by
  have h : Rate k (fun i => ((1/4:ℝ)^M)^(k i)) ((1/4:ℝ)^M) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have p := hp i
    dsimp only
    rw [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ (by positivity),rpow_one]
  have u := product (constant hk (by norm_num : (0:ℝ) < 2*(1/4)^2)) h
    (fun _ => by positivity) (fun _ => by positivity)
  rw [one_mul] at u
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) u
  dsimp only
  rw [pow_add,pow_mul (1/4:ℝ) M]
  rw [mul_assoc,mul_comm ((1/4:ℝ)^2)]

theorem long_width (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hm : sufficient a b M) (hn : ∀ᶠ i in atTop, M*k i+2 ≤ n i) :
    Rate k (fun i => W a b (k i) (n i)) (value a b M) := by
  have h := reference lo ab hi hk hp hm.1
  have l := product (constant hk (by norm_num : (0:ℝ) < 1/2)) h
    (fun _ => by norm_num) (fun i => wn _ _ _ _)
  rw [one_mul] at l
  have u := addition hk h (tail_rate hk hp M) (fun i => wn _ _ _ _) (fun i => by positivity)
  rw [max_eq_left (hm.2.trans (lower lo ab hi hm.1))] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [hn] with i g
    apply Real.rpow_le_rpow (mul_nonneg (by norm_num) (wn _ _ _ _)) _ (by positivity)
    linarith [mono lo hi (by omega) g (k i)]
  · filter_upwards [hn] with i g
    exact Real.rpow_le_rpow (wn _ _ _ _) (extend lo hi (by omega) g _) (by positivity)

theorem longer (hp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (hm : 0 < M) (ht : t < 1/(M:ℝ)) :
    ∀ᶠ i in atTop, M*k i+2 ≤ d i+2 := by
  filter_upwards [ratio.eventually_lt (ref_ratio hk hp hm) ht] with i g
  have p := hp i
  have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (show
    (k i:ℝ)/((d i+2:ℕ):ℝ) < (k i:ℝ)/((M*k i+2:ℕ):ℝ) from g)
  have z := lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)
  exact_mod_cast z.le

theorem plateau (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (hm : sufficient a b M) (ht : 0 < t) (hu : t < 1/(M:ℝ)) :
    Charge.exponent a b t = Charge.exponent a b (1/(M:ℝ)) := by
  have p := hm.1
  have w := long_width lo ab hi hk hp hm (longer hp hk ratio (by omega) hu)
  have u := hu.trans ((div_lt_one (by positivity)).mpr (by exact_mod_cast p) : 1/(M:ℝ) < 1)
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  have g := of_row lo ab hi hk hp hd ht ratio (Charge.equation7_arc lo ab hi hn ht u ratio).2
  exact neg_injective (exp_injective (tendsto_nhds_unique g w))

#print axioms exists_cut
#print axioms long_width
#print axioms plateau
end
end Passive.Long
