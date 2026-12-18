import Passive.ArcEnergy

/-! Pure shift, signed monomials, arbitrary real readout and arbitrary
decoder. The energy functional uses all caps, with the two masses fixed. -/
namespace Passive.Charge
noncomputable section
open Sensor Real Filter Topology Quantile Arc Rates
variable {a b t r : ℝ} {d k : ℕ → ℕ}

def exponent (a b t : ℝ) := deriv (F a b) t / (2*t)

theorem equation7_arc (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hn : Tendsto (fun i => d i+2) atTop atTop)
    (ht : 0 < t) (hu : t < 1)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    DifferentiableAt ℝ (F a b) t ∧
    Tendsto (fun i => -log (row (d i) ab 0 (k i)) / (2*(k i:ℝ))) atTop
      (𝓝 (exponent a b t)) := by
  obtain ⟨D,C,hc,trial⟩ := contact _ _ ht hu (arc_finite lo ab hi t ht.le hu.le)
  have six : ∀ (j : ℕ → ℕ) (s : ℝ), 0 < s → s < 1 →
      Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 s) →
      Tendsto (fun i => (∑ l ∈ Finset.range (j i), log (row (d i) ab 0 l))/((d i+2:ℕ):ℝ)^2)
        atTop (𝓝 (-F a b s)) := by
    intro j s hs hs' h
    apply equation6_arc lo ab hi hn _ hs.le hs'.le h
    filter_upwards [h.eventually_lt_const hs'] with i g
    have p := (div_lt_one (by positivity : 0 < ((d i+2:ℕ):ℝ))).mp g
    exact_mod_cast p.le
  obtain ⟨der,lim⟩ := equation7 hn (fun i => row_pos (d i) ab 0)
    (fun i => sorted (d i) ab 0) six ht hu r hc trial
  exact ⟨der.differentiableAt,by rw [exponent,der.deriv]; exact lim⟩

theorem nonneg (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (hu : t < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    0 ≤ exponent a b t := by
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  have lim := (equation7_arc lo ab hi hn ht hu ratio).2
  have z : Tendsto (fun i => (-log 4)/(2*(k i:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp hk))
  apply le_of_tendsto_of_tendsto' z lim
  intro i
  obtain ⟨N,reg⟩ := prepared (d i) lo ab hi
  have h := (shift_width lo ab hi reg (hd i)).1.trans (Leak.below (Leak.feasible _ _))
  have ub : row (d i) ab 0 (k i) ≤ 4 := by
    nlinarith [sq_sqrt (row_pos (d i) ab 0 (k i)).le,sqrt_nonneg (row (d i) ab 0 (k i))]
  exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log (row_pos _ _ _ _) ub))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem theorem12_interior {ε : ℕ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (hu : t < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    DifferentiableAt ℝ (F a b) t ∧
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(exponent a b t))) r)) := by
  obtain ⟨D,hD,h⟩ := shift_energy (arcX a b) arcY lo ab hi hk hp hd ht hu ratio
    (fun s hs hs' => ⟨_,arc_finite lo ab hi s hs.le hs'.le⟩)
    (empirical_arc ab) (draw_arc a b) he er
  change HasDerivAt (F a b) D t at hD
  exact ⟨hD.differentiableAt,by rw [exponent,hD.deriv]; exact h⟩

theorem noiseless (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (hu : t < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b 0 (k i))
      (exp (-(exponent a b t))) := by
  have noise : Rate k (fun _ => 0) 0 := by
    unfold Rate
    convert (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))) using 1
    funext i
    exact Real.zero_rpow (by have := hp i; positivity)
  have h := (theorem12_interior lo ab hi hk hp hd ht hu ratio (fun _ => le_rfl) noise).2
  have p := nonneg lo ab hi hk hd ht hu ratio
  rwa [max_eq_left (exp_pos _).le,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr p))] at h

theorem noisy_log {ε : ℕ → ℝ} {γ : ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (hu : t < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (he : ∀ i, 0 < ε i) (hg : 0 ≤ γ)
    (lim : Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun i =>
      -log (risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))/(k i:ℝ))
      atTop (𝓝 (min (exponent a b t) γ)) := by
  have h := (theorem12_interior lo ab hi hk hp hd ht hu ratio
    (fun i => (he i).le) (noise he lim)).2
  apply clipped_exponent h _ (nonneg lo ab hi hk hd ht hu ratio) hg
  intro i
  apply lt_of_lt_of_le _ (finite_risk lo ab hi (hd i) (he i).le).1
  have ha := sub_pos.mpr ab
  have p := he i
  positivity

#print axioms noisy_log
#print axioms equation7_arc
#print axioms nonneg
#print axioms theorem12_interior
#print axioms noiseless
end
end Passive.Charge
