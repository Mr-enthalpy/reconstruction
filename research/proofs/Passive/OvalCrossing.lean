import Passive.OvalReversal
import Passive.Platform

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real Quantile Set
variable (F : Family) {e t : ℝ} {d k : ℕ → ℕ}

def profile (h : e ∈ Icc (0:ℝ) (1/64)) (t : ℝ) :=
  if t ≤ 1/2 then F.value e
  else if t = 1 then F.shortValue e else (F.segment h).exponent t

theorem profile_limit (h : e ∈ Icc (0:ℝ) (1/64))
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (ht : t ∈ Icc (0:ℝ) 1)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => F.index e (d i) (k i) 0) atTop (𝓝 (F.profile h t)) := by
  unfold profile
  split_ifs with u w
  · apply (F.plateau_index h hk hp hd _).1
    rcases ht.1.eq_or_lt with a|a
    · subst t
      left
      filter_upwards [Long.longer hp hk r (by decide : 0 < 2) (by positivity)] with i j
      exact Nat.le_of_add_le_add_right j
    · exact Or.inr ⟨_,a,u,r⟩
  · subst t
    exact (F.equation25 h hk hp hd r).1
  · exact (F.interior h hk hp hd (by linarith) (lt_of_le_of_ne ht.2 w) r).1

theorem approximate (h : e ∈ Icc (0:ℝ) (1/64)) (ht : t ∈ Icc (1/2:ℝ) 1) (n : ℕ) :
    ∃ k d : ℕ, n < k ∧ k < d+2 ∧ dist t (mass (d+2) k) < 1/((n:ℝ)+1) ∧
      dist (F.index e d k 0) (F.profile h t) < 1/((n:ℝ)+1) := by
  have hk : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have a : 0 < t := by linarith [ht.1]
  obtain ⟨d,hk',r⟩ := Long.realize hk a ht.2
  have w := F.profile_limit h hk (fun i => Nat.succ_pos i) hk' ⟨a.le,ht.2⟩ r
  have u := Metric.tendsto_nhds.mp r (1/((n:ℝ)+1)) (by positivity)
  have v := Metric.tendsto_nhds.mp w (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨i,j,f,g⟩ := ((eventually_ge_atTop n).and (u.and v)).exists
  exact ⟨i+1,d i,by omega,hk' i,by rw [dist_comm]; exact f,g⟩

theorem profile_continuous (h : e ∈ Icc (0:ℝ) (1/64)) :
    ContinuousOn (F.profile h) (Icc (1/2:ℝ) 1) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro t x hx
  choose k d small hd m w using fun i => F.approximate h (t i).property i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => (small i).le) tendsto_id
  have r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 x.val) :=
    ((continuous_subtype_val.tendsto x).comp hx).congr_dist
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun i => (m i).le))
  have y := F.profile_limit h hk (fun i => by have := small i; omega) hd
    ⟨by linarith [x.property.1],x.property.2⟩ r
  exact Filter.Tendsto.congr_dist y (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => dist_nonneg) (fun i => (w i).le))

theorem ratio_crossing (h : e ∈ Icc (0:ℝ) (1/64)) (p : 0 < e) (l : F.l < 1)
    (small : 12000*e ≤ F.f ∨ F.l = Threshold.critical F.a F.b ∧ 12000*e ≤ F.g) :
    ∃ t ∈ Ioo (1/2:ℝ) 1, F.profile h t =
      F.profile (e := 0) (by constructor <;> norm_num) t := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) (1/64) := by constructor <;> norm_num
  obtain ⟨a,b⟩ := F.loss h p l small
  let g := F.profile h - F.profile z
  have lo : g (1/2) < 0 := by simpa [g,profile] using sub_neg.mpr b
  have hi : 0 < g 1 := by
    norm_num [g,profile]
    exact a
  have c : ContinuousOn g (Icc (1/2:ℝ) 1) := (F.profile_continuous h).sub (F.profile_continuous z)
  obtain ⟨x,hx,r⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1) c
    (show (0:ℝ) ∈ Icc (g (1/2)) (g 1) from ⟨lo.le,hi.le⟩)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,sub_eq_zero.mp r⟩
  · intro i; rw [← i] at r; exact lo.ne r
  · intro i; rw [i] at r; exact hi.ne' r

#print axioms profile_limit
#print axioms profile_continuous
#print axioms ratio_crossing
end
end Passive.Ellipse.Family
