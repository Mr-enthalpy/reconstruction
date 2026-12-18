import Passive.NearLower
import Passive.NearFull

namespace Passive.Exterior
noncomputable section
open Filter Topology Real Quantile Arc
variable {a b : ℝ} {n k : ℕ → ℕ}

theorem small_log (hn : Tendsto n atTop atTop) (hp : ∀ i, 0 < n i)
    (ratio : Tendsto (fun i => (n i:ℝ)/k i) atTop (𝓝 1)) :
    Tendsto (fun i => log (4*(n i:ℝ)^3)/k i) atTop (𝓝 0) := by
  have e : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have c : Tendsto (fun i => log 4/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop e
  have t : Tendsto (fun i => log (n i:ℝ)/(n i:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp e
  have g := (c.add (t.const_mul 3)).mul ratio
  rw [mul_zero,add_zero,zero_mul] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  have p : 0 < (n i:ℝ) := by exact_mod_cast hp i
  dsimp only
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  rw [show log 4/(n i:ℝ)+3*(log (n i:ℝ)/n i) =
    (log 4+3*log (n i:ℝ))/n i by ring,div_mul_div_cancel₀ p.ne']

theorem near_one (lo : 0 ≤ a) (ab : a < b) {c : ℝ} (hc : c < rate a b 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ c < rate a b h := by
  have ha : 1 ≤ offset a b := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
  have hb : 0 ≤ scale a b := div_nonneg (by norm_num) (sub_nonneg.mpr ab.le)
  have pos : 0 < offset a b + scale a b * 1 + √((offset a b + scale a b*1)^2-1) := by
    linarith [sqrt_nonneg ((offset a b + scale a b*1)^2-1)]
  have h : ContinuousAt (rate a b) 1 := by
    unfold rate height
    exact ContinuousAt.log (by fun_prop) pos.ne'
  have q := h.continuousWithinAt (s := Set.Iio 1)
  obtain ⟨u,hu,hl,hh⟩ := ((q.eventually (lt_mem_nhds hc)).and
    ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one' ℝ))))).exists
  exact ⟨u,hh.le,hl,hu⟩

theorem edge {L : ℕ → ℝ} (lo : 0 ≤ a) (ab : a < b)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < n i)
    (ratio : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 1))
    (pos : ∀ i, 0 < L i)
    (low : ∀ i, exp (-(n i*rate a b 1))/(4*(n i:ℝ)^3) ≤ L i)
    (high : ∀ h : ℝ, 0 ≤ h → h < 1 → ∀ i, L i ≤
      4*(n i:ℝ)^3 * exp (((n i-k i:ℕ):ℝ)*rate h 1 1 - k i*rate a b h)) :
    Tendsto (fun i => -log (L i)/(k i:ℝ)) atTop (𝓝 (rate a b 1)) := by
  have r : Tendsto (fun i => (n i:ℝ)/k i) atTop (𝓝 1) := by
    simpa only [mass,inv_div,inv_one] using ratio.inv₀ one_ne_zero
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  have pn (i) := (hp i).trans (hd i)
  have err := small_log hn pn r
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨h,hh,hu,g⟩ := near_one lo ab hc
    have l := ((tendsto_const_nhds (x := rate a b h)).sub
      ((r.sub_const 1).mul_const (rate h 1 1))).sub err
    rw [sub_self,zero_mul,sub_zero,sub_zero] at l
    filter_upwards [l.eventually_const_lt g] with i he
    have p : 0 < (k i:ℝ) := by exact_mod_cast hp i
    have y := pn i
    have e := log_le_log (pos i) (high h hh hu i)
    rw [log_mul (by positivity) (by positivity),log_exp,Nat.cast_sub (hd i).le] at e
    apply he.trans_le
    dsimp only
    field_simp
    rw [mul_comm (4:ℝ)] at e
    linarith
  · intro c hc
    have l := (r.mul_const (rate a b 1)).add err
    rw [one_mul,add_zero] at l
    filter_upwards [l.eventually_lt_const hc] with i he
    have p : 0 < (k i:ℝ) := by exact_mod_cast hp i
    have y := pn i
    have e := log_le_log (by positivity) (low i)
    rw [log_div (by positivity) (by positivity),log_exp] at e
    apply lt_of_le_of_lt _ he
    dsimp only
    field_simp
    rw [mul_comm (4:ℝ)] at e
    linarith

#print axioms edge
end
end Passive.Exterior
