import Passive.Platform

namespace Passive.Long
noncomputable section
open Filter Real Set Quantile Rates
open scoped Topology
variable {a b : ℝ}

def root (a b t : ℝ) := exp (-Q a b t)

theorem approximate_root (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    ∃ k d : ℕ, n < k ∧ k < d+2 ∧ dist t (mass (d+2) k) < 1/((n:ℝ)+1) ∧
      dist (W a b k (d+2) ^ (k:ℝ)⁻¹) (root a b t) < 1/((n:ℝ)+1) := by
  have hk : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  obtain ⟨d,h,r⟩ := realize hk ht.1 ht.2
  have w := at_ratio lo ab hi hk (fun i => Nat.succ_pos i) h r
  have u := Metric.tendsto_nhds.mp r (1/((n:ℝ)+1)) (by positivity)
  have v := Metric.tendsto_nhds.mp w (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨i,e,f,g⟩ := ((eventually_ge_atTop n).and (u.and v)).exists
  exact ⟨i+1,d i,by omega,h i,by rw [dist_comm]; exact f,g⟩

theorem continuous_root (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    ContinuousOn (root a b) (Ioc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro t x hx
  choose k d small hd m w using fun i => approximate_root lo ab hi (t i).property i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => (small i).le) tendsto_id
  have r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 x.val) :=
    ((continuous_subtype_val.tendsto x).comp hx).congr_dist
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun i => (m i).le))
  have y := at_ratio lo ab hi hk (fun i => by have := small i; omega) hd r
  exact Filter.Tendsto.congr_dist y (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => dist_nonneg) (fun i => (w i).le))

theorem continuous_exponent (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    ContinuousOn (Q a b) (Icc (0:ℝ) 1) := by
  have c : ContinuousOn (Q a b) (Ioc (0:ℝ) 1) := by
    simpa [root] using ((continuous_root lo ab hi).log
      (fun t _ => (exp_pos _).ne')).neg
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    obtain ⟨M,hm⟩ := exists_cut a b
    have p := hm.1
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    refine ⟨1/(M:ℝ),by positivity,?_⟩
    intro x hx d
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1] at d
    rwa [flat lo ab hi hm hx.1 d.le,dist_self]
  · apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,p,q⟩ := Metric.continuousWithinAt_iff.mp (c t ⟨h,ht.2⟩) ε he
    refine ⟨min δ t,lt_min p h,?_⟩
    intro x hx d
    have e := (lt_min_iff.mp d).2
    rw [Real.dist_eq,abs_lt] at e
    exact q ⟨by linarith [e.1],hx.2⟩ (lt_min_iff.mp d).1

#print axioms continuous_root
#print axioms continuous_exponent
end
end Passive.Long
