import Passive.OvalEnvelope

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real Quantile Set
variable (F : Family) {e ε δ x y : ℝ} (h : e ∈ Icc (0:ℝ) (1/64)) {d k : ℕ}

def truncate (k : ℕ) (ε x : ℝ) := if ε = 0 then x else min x (-log (min 1 ε)/(k:ℝ))

theorem truncate_le : |truncate k ε x-truncate k ε y| ≤ |x-y| := by
  unfold truncate
  split
  · exact le_rfl
  · exact (abs_min_sub_min_le_max ..).trans (max_le le_rfl (by simp))

theorem max_log (u : 0 < x) (p : 0 ≤ ε) :
    -log (max x (min 1 ε))/(k:ℝ) = truncate k ε (-log x/(k:ℝ)) := by
  unfold truncate
  split_ifs with z
  · simp [z,u.le]
  have v : 0 < min 1 ε := lt_min zero_lt_one (lt_of_le_of_ne p (Ne.symm z))
  rcases le_total x (min 1 ε) with l|l
  · rw [max_eq_right l,min_eq_right (div_le_div_of_nonneg_right
        (neg_le_neg (log_le_log u l)) (Nat.cast_nonneg k))]
  · rw [max_eq_left l,min_eq_left (div_le_div_of_nonneg_right
        (neg_le_neg (log_le_log v l)) (Nat.cast_nonneg k))]

include h in
theorem finite_noise (hd : k < d+2) (p : 0 ≤ ε) :
    |F.index e d k ε-truncate k ε (F.index e d k 0)| ≤ log F.bound/(k:ℝ) := by
  let W := max (F.reading e d k 0) (min 1 ε)
  have a := F.reading_pos h hd (ε := 0) le_rfl
  have b := F.reading_pos h hd p
  have w : 0 < W := a.trans_le (le_max_left ..)
  have g : 0 < F.bound := zero_lt_one.trans_le F.bound_one
  have t := F.envelope h hd p
  have l := log_le_log w t.1
  have r := log_le_log b t.2
  rw [log_mul g.ne' b.ne'] at l
  rw [log_mul g.ne' w.ne'] at r
  rw [index,index,← max_log a p,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  change |-log (F.reading e d k ε) - -log W| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem all_windows (p : 0 < δ) :
    ∃ K : ℕ, ∀ k d : ℕ, K ≤ k → k < d+2 → ∀ ε : ℝ, 0 ≤ ε →
      |F.index e d k ε-truncate k ε (F.profile h (mass (d+2) k))| < δ := by
  obtain ⟨N,a⟩ := F.uniform h (half_pos p)
  have c : Tendsto (fun k : ℕ => log F.bound/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,b⟩ := eventually_atTop.1 (c.eventually_lt_const (half_pos p))
  refine ⟨max 1 (max M N),?_⟩
  intro k d u hd v hv
  have r := (max_le_iff.mp (max_le_iff.mp u).2)
  have j := (F.finite_noise h hd hv).trans_lt (b k r.1)
  have t := (truncate_le (k := k) (ε := v)).trans_lt (a k d r.2 hd)
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

#print axioms truncate_le
#print axioms finite_noise
#print axioms all_windows
end
end Passive.Ellipse.Family
