import Passive.OvalCrossing

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real Quantile Set
variable (F : Family) {e δ : ℝ} (h : e ∈ Icc (0:ℝ) (1/64))

theorem full_continuity : ContinuousOn (F.profile h) (Icc (0:ℝ) 1) := by
  have c : ContinuousOn (F.profile h) (Icc (0:ℝ) (1/2)) := by
    apply (continuousOn_const (c := F.value e)).congr
    intro x hx
    exact if_pos hx.2
  apply (c.union_of_isClosed (F.profile_continuous h) isClosed_Icc isClosed_Icc).mono
  intro x hx
  rcases le_total x (1/2) with j|j
  · exact Or.inl ⟨hx.1,j⟩
  · exact Or.inr ⟨j,hx.2⟩

theorem uniform (p : 0 < δ) :
    ∃ K : ℕ, ∀ k d : ℕ, K ≤ k → k < d+2 →
      |F.index e d k 0 - F.profile h (mass (d+2) k)| < δ := by
  by_contra! bad
  choose k d large size far using fun i : ℕ => bad (i+1)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (large i)) tendsto_id
  let m := fun i => mass (d i+2) (k i)
  have hm (i) : m i ∈ Icc (0:ℝ) 1 := by
    constructor
    · unfold m mass; positivity
    · apply (div_le_one (by positivity : 0 < ((d i+2:ℕ):ℝ))).mpr
      exact_mod_cast (size i).le
  obtain ⟨t,ht,φ,a,b⟩ := isCompact_Icc.tendsto_subseq hm
  have q := F.profile_limit h (hk.comp a.tendsto_atTop)
    (fun i => Nat.zero_lt_succ _ |>.trans_le (large (φ i))) (fun i => size (φ i)) ht b
  have r := (F.full_continuity h t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ b
      (Eventually.of_forall fun i => hm (φ i)))
  obtain ⟨i,j⟩ := ((q.sub r).abs.eventually_lt_const
    (by rw [sub_self,abs_zero]; exact p : |F.profile h t-F.profile h t| < δ)).exists
  exact (far (φ i)).not_gt j

#print axioms full_continuity
#print axioms uniform
end
end Passive.Ellipse.Family
