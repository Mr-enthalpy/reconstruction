import Passive.OvalJoint

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real Quantile Set
variable (F : Family) {Θ : Type} {η : Θ → ℝ} {e ε δ : ℝ} {k d : ℕ}

theorem finite_joint (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64))
    (θ : Θ) (hd : k < d+4) (p : 0 ≤ ε) :
    |(-log (F.jointRisk η d k ε)/(k:ℝ)) -
      truncate k (ε+diameter η) (F.index (η θ) (d+2) k 0)| ≤ log (6*F.bound)/(k:ℝ) := by
  have b := diameter_spec a θ
  have dp : 0 ≤ diameter η := (abs_nonneg _).trans (b.1 θ θ)
  let W := max (F.reading (η θ) (d+2) k 0) (min 1 (ε+diameter η))
  have s := F.reading_pos (a θ) (d := d+2) hd (ε := 0) le_rfl
  have j := (F.reading_pos (a θ) (d := d+2) hd p).trans_le (F.sandwich a b θ d k ε).1
  have w : 0 < W := s.trans_le (le_max_left ..)
  have g : 0 < 6*F.bound := by linarith [F.bound_one]
  have t := F.joint_bound a b θ hd p
  have l := log_le_log w t.1
  have r := log_le_log j t.2
  rw [log_mul g.ne' j.ne'] at l
  rw [log_mul g.ne' w.ne'] at r
  rw [index,← max_log s (add_nonneg p dp),← sub_div,abs_div,
    abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  change |-log (F.jointRisk η d k ε) - -log W| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- A single cutoff independent of the state set, its diameter, the window,
and the noise. Only the anchor camera and input ratio interval stay fixed. -/
theorem all_calibrations (h : e ∈ Icc (0:ℝ) (1/64)) (p : 0 < δ) :
    ∃ K : ℕ, ∀ k d : ℕ, K ≤ k → k < d+4 → ∀ ε : ℝ, 0 ≤ ε →
      ∀ (T : Type) (f : T → ℝ), (∀ i, f i ∈ Icc (0:ℝ) (1/64)) → (∃ θ, f θ = e) →
      |(-log (F.jointRisk f d k ε)/(k:ℝ)) -
        truncate k (ε+diameter f) (F.profile h (mass (d+4) k))| < δ := by
  obtain ⟨N,a⟩ := F.uniform h (half_pos p)
  have c : Tendsto (fun k : ℕ => log (6*F.bound)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,b⟩ := eventually_atTop.1 (c.eventually_lt_const (half_pos p))
  refine ⟨max 1 (max M N),?_⟩
  rintro k d u hd v hv T f hf ⟨θ,eq⟩
  have r := max_le_iff.mp (max_le_iff.mp u).2
  have j := (F.finite_joint hf θ hd hv).trans_lt (b k r.1)
  rw [eq] at j
  have t := (truncate_le (k := k) (ε := v+diameter f)).trans_lt (a k (d+2) r.2 hd)
  change |_-truncate k (v+diameter f) (F.profile h (mass (d+2+2) k))| < δ
  exact (abs_sub_le _ (truncate k (v+diameter f) (F.index e (d+2) k 0)) _).trans_lt
    (by linarith)

#print axioms finite_joint
#print axioms all_calibrations
end
end Passive.Ellipse.Family
