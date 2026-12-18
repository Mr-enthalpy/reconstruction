import Passive.Saturation

namespace Passive.Long
noncomputable section
open Filter Topology Real Quantile Arc Sensor Rates
variable {a b t r : ℝ} {d k : ℕ → ℕ} {M N : ℕ}

theorem independent (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hm : sufficient a b M) (hn : sufficient a b N) :
    Charge.exponent a b (1/(M:ℝ)) = Charge.exponent a b (1/(N:ℝ)) := by
  let k := fun i : ℕ => i+1
  let n := fun i => (M+N)*k i+2
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hp : ∀ i, 0 < k i := fun i => Nat.succ_pos _
  have g : ∀ i, M*k i+2 ≤ n i ∧ N*k i+2 ≤ n i := by
    intro i
    unfold n
    rw [add_mul]
    omega
  have x := long_width lo ab hi hk hp hm (Eventually.of_forall fun i => (g i).1)
  have y := long_width lo ab hi hk hp hn (Eventually.of_forall fun i => (g i).2)
  exact neg_injective (exp_injective (tendsto_nhds_unique x y))

/-- Parameterized by readouts per pixel, including both endpoints. -/
def Q (a b t : ℝ) :=
  if t = 1 then Exterior.endpoint a b
  else if t = 0 then Charge.exponent a b (1/((exists_cut a b).choose:ℝ))
  else Charge.exponent a b t

theorem at_zero (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hm : sufficient a b M) :
    Q a b 0 = Charge.exponent a b (1/(M:ℝ)) := by
  simpa [Q] using independent lo ab hi (exists_cut a b).choose_spec hm

theorem at_inner (a b : ℝ) (ht : 0 < t) (hu : t < 1) :
    Q a b t = Charge.exponent a b t := by simp [Q,ht.ne',hu.ne]

theorem at_ratio (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Rate k (fun i => W a b (k i) (d i+2)) (exp (-Q a b t)) := by
  have ht : 0 ≤ t := ge_of_tendsto' ratio (fun i => by unfold mass; positivity)
  have hu : t ≤ 1 := le_of_tendsto' ratio fun i =>
    (div_le_one (by positivity)).mpr (by exact_mod_cast (hd i).le)
  rcases hu.eq_or_lt with e|hu
  · subst t
    rw [show Q a b 1 = Exterior.endpoint a b by simp [Q]]
    exact of_row lo ab hi hk hp hd zero_lt_one ratio
      (Exterior.last_spectrum lo ab hi hk hp hd ratio)
  rcases ht.eq_or_lt with e|ht
  · subst t
    obtain ⟨M,hm⟩ := exists_cut a b
    have := hm.1
    rw [at_zero lo ab hi hm]
    exact long_width lo ab hi hk hp hm (longer hp hk ratio (by omega) (by positivity))
  rw [at_inner a b ht hu]
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  exact of_row lo ab hi hk hp hd ht ratio (Charge.equation7_arc lo ab hi hn ht hu ratio).2

theorem nonneg (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    0 ≤ Q a b t := by
  apply neg_nonpos.mp
  apply exp_le_one_iff.mp
  apply le_of_tendsto' (at_ratio lo ab hi hk hp hd ratio)
  intro i
  exact Real.rpow_le_one (wn _ _ _ _) (Leak.below (Leak.feasible _ _)) (by positivity)

theorem theorem12 {ε : ℕ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-Q a b t)) r)) := by
  choose N reg using fun i => prepared (d i) lo ab hi
  apply fixed_rate hk ab (by linarith) reg _ er he
  have e : (fun i => Leak.width (k i) (curve (N i))) =
      (fun i => W a b (k i) (d i+2)) := funext fun i => same lo hi (reg i)
  rw [e]
  exact at_ratio lo ab hi hk hp hd ratio

theorem noiseless (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b 0 (k i))
      (exp (-Q a b t)) := by
  have h : Rate k (fun _ => 0) 0 := by
    unfold Rate
    convert (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))) using 1
    funext i
    exact Real.zero_rpow (by have := hp i; positivity)
  have l := theorem12 lo ab hi hk hp hd ratio (fun _ => le_rfl) h
  rwa [max_eq_left (exp_pos _).le,min_eq_right (exp_le_one_iff.mpr
    (neg_nonpos.mpr (nonneg lo ab hi hk hp hd ratio)))] at l

theorem positive (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    {d k : ℕ} {ε : ℝ} (hd : k < d+2) (he : 0 ≤ ε) :
    0 < risk 0 (fun _ : Unit => idealCamera (d+1)) a b ε k := by
  apply lt_of_lt_of_le _ (finite_risk lo ab hi hd he).1
  have ha := sub_pos.mpr ab
  have := row_pos d ab 0 k
  positivity

theorem noisy_log {ε : ℕ → ℝ} {γ : ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (he : ∀ i, 0 < ε i) (hg : 0 ≤ γ)
    (lim : Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun i =>
      -log (risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))/(k i:ℝ))
      atTop (𝓝 (min (Q a b t) γ)) := by
  exact clipped_exponent (theorem12 lo ab hi hk hp hd ratio
    (fun i => (he i).le) (noise he lim)) (fun i => positive lo ab hi (hd i) (he i).le)
    (nonneg lo ab hi hk hp hd ratio) hg

#print axioms independent
#print axioms at_zero
#print axioms at_ratio
#print axioms theorem12
#print axioms noiseless
#print axioms noisy_log
end
end Passive.Long
