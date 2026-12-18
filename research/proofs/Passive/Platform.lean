import Passive.LongLimit

namespace Passive.Long
noncomputable section
open Filter Topology Real Quantile Arc Sensor Rates
variable {a b t u : ℝ} {k : ℕ → ℕ} {M : ℕ}

theorem realize (hk : Tendsto k atTop atTop)
    (ht : 0 < t) (hu : t ≤ 1) :
    ∃ d : ℕ → ℕ, (∀ i, k i < d i+2) ∧
      Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t) := by
  let d := fun i => ⌊t⁻¹*(k i:ℝ)⌋₊
  refine ⟨d,fun i => ?_,?_⟩
  · have h : k i ≤ d i := Nat.le_floor
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_inv₀ ht |>.mpr hu))
    omega
  have hn : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have g : Tendsto (fun i => (d i:ℝ)/(k i:ℝ)) atTop (𝓝 t⁻¹) :=
    (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr ht.le)).comp hn
  have z : Tendsto (fun i => 2/(k i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h := (g.add z).inv₀ (by positivity)
  simpa only [add_zero,inv_inv,← add_div,inv_div,mass,Nat.cast_add,Nat.cast_ofNat] using h

theorem ordered (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (ht : 0 < t) (h : t < u) (hu : u ≤ 1) : Q a b t ≤ Q a b u := by
  let k := fun i : ℕ => i+1
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hp : ∀ i, 0 < k i := fun i => Nat.succ_pos _
  obtain ⟨d,hd,r⟩ := realize hk ht (h.le.trans hu)
  obtain ⟨e,he,s⟩ := realize hk (ht.trans h) hu
  have l := at_ratio lo ab hi hk hp he s
  have g := product (constant hk (by norm_num : (0:ℝ) < 2)) (at_ratio lo ab hi hk hp hd r)
    (fun _ => by norm_num) (fun _ => wn _ _ _ _)
  rw [one_mul] at g
  apply neg_le_neg_iff.mp
  apply Real.exp_le_exp.mp
  apply le_of_tendsto_of_tendsto l g
  filter_upwards [r.eventually_lt s h] with i hi'
  have w := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (show
    (k i:ℝ)/((d i+2:ℕ):ℝ) < (k i:ℝ)/((e i+2:ℕ):ℝ) from hi')
  have v : e i+2 ≤ d i+2 := by
    exact_mod_cast (lt_of_mul_lt_mul_left w (Nat.cast_nonneg _)).le
  exact rpow_le_rpow (wn _ _ _ _) (mono lo hi (by omega) v _) (by positivity)

theorem flat (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hm : sufficient a b M) (ht : 0 ≤ t) (hu : t ≤ 1/(M:ℝ)) :
    Q a b t = Q a b 0 := by
  rcases ht.eq_or_lt with e|ht
  · rw [e]
  have p := hm.1
  have w : 1/(M:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast p)
  rw [at_inner a b ht (hu.trans_lt w),at_zero lo ab hi hm]
  rcases hu.eq_or_lt with e|hu
  · rw [e]
  let k := fun i : ℕ => i+1
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  obtain ⟨d,hd,r⟩ := realize hk ht (hu.le.trans w.le)
  exact plateau lo ab hi hk (fun i => Nat.succ_pos _) hd r hm ht hu

theorem monotone (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    MonotoneOn (Q a b) (Set.Icc 0 1) := by
  intro t ht u hu h
  rcases h.eq_or_lt with e|h
  · exact le_of_eq (congrArg _ e)
  rcases ht.1.eq_or_lt with e|p
  · subst t
    obtain ⟨M,hm⟩ := exists_cut a b
    have := hm.1
    rcases le_or_gt u (1/(M:ℝ)) with g|g
    · exact (flat lo ab hi hm hu.1 g).symm.le
    rw [← flat lo ab hi hm (by positivity : (0:ℝ) ≤ 1/(M:ℝ)) le_rfl]
    exact ordered lo ab hi (by positivity) g hu.2
  exact ordered lo ab hi p h hu.2

theorem example_cut : sufficient 0 (1/4) 3 ∧ ¬sufficient 0 (1/4) 2 := by
  have z : exp (-Exterior.endpoint 0 (1/4)) = (9+√80)⁻¹ := by
    rw [exp_neg,Exterior.endpoint,Exterior.height,exp_log (by positivity)]
    norm_num
  rw [sufficient,sufficient,z]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 80)
  constructor
  · exact ⟨by decide,(le_inv_comm₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
  · intro g
    have := (le_inv_comm₀ (by positivity) (by positivity)).mp g.2
    norm_num at this
    nlinarith [Real.sqrt_nonneg 80]

#print axioms flat
#print axioms monotone
#print axioms example_cut
end
end Passive.Long
