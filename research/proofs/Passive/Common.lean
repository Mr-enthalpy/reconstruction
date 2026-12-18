import Passive.Angle

/-! A single approximation problem with one coefficient choice per
candidate ratio, shared across the calibration set. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r e Δ R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

def Aligned (u v : Space n) (e : ℝ) := ‖u-v‖ ≤ e ∨ ‖u+v‖ ≤ e

def Common (k : ℕ) (N : Θ → Ratios a b → Space n) (e : ℝ) :=
  0 ≤ e ∧ ∃ A : V k →ₗ[ℝ] Space n, ∀ t, ∃ v, ∀ μ, Aligned (N μ t) (A v) e

def shared (k : ℕ) (N : Θ → Ratios a b → Space n) := sInf {e | Common k N e}

theorem align_angle (u v : Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Aligned v u (2*‖offLine u v‖) := by
  have h := angle_sq u v hu hv
  have b := abs_le.mp ((abs_real_inner_le_norm v u).trans (show ‖v‖*‖u‖ ≤ 1 by rw [hu,hv]; norm_num))
  rcases le_total 0 (inner ℝ v u) with a|a
  · left
    have q := norm_sub_sq_real v u
    rw [hv,hu] at q
    nlinarith [norm_nonneg (offLine u v),mul_nonneg a (sub_nonneg.mpr b.2)]
  · right
    have q := norm_add_sq_real v u
    rw [hv,hu] at q
    nlinarith [norm_nonneg (offLine u v),mul_nonpos_of_nonpos_of_nonneg a
      (by linarith [b.1] : 0 ≤ 1+inner ℝ v u)]

theorem align_push {u v z : Space n} {h : ℝ} (hu : Aligned v u h) (hz : ‖u-z‖ ≤ e) :
    Aligned v z (e+h) := by
  rcases hu with a|a
  · left
    exact (norm_sub_le_norm_sub_add_norm_sub v u z).trans (by linarith)
  · right
    rw [show v+z=v+u-(u-z) by abel]
    exact (norm_sub_le _ _).trans (by linarith)

theorem common_upper (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ) (k : ℕ) :
    shared k norms ≤ width k (curve (norms θ)) + 2*spread norms θ := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (show {r | Fits k (curve (norms θ)) r}.Nonempty from ⟨1,feasible _ _⟩)
  rintro r ⟨hr,S,good⟩
  rw [sub_le_iff_le_add]
  apply csInf_le (show BddBelow {r | Common k norms r} from ⟨0,fun _ p => p.1⟩)
  let u : Ratios a b := ⟨a,le_rfl,(reg θ).interval.le⟩
  have hs := (norm_nonneg _).trans (angle_le reg θ θ u)
  let A := (coords n).symm.toLinearMap.comp S
  refine ⟨by positivity,A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := good t
  have approx : ‖norms θ t-A v‖ ≤ r := by
    unfold curve at hv
    rw [norm_coords,(reg θ).unit,mul_one] at hv
    rw [← norm_coords,map_sub]
    change len (coords n (norms θ t)-coords n ((coords n).symm (S v))) ≤ r
    rw [LinearEquiv.apply_symm_apply]
    exact hv
  refine ⟨v,fun μ => align_push ?_ approx⟩
  have q := angle_le reg θ μ t
  rcases align_angle _ _ ((reg θ).unit t) ((reg μ).unit t) with p|p
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem aligned_dot {u v y : Space n} (h : Aligned u v e) :
    |inner ℝ u y| ≤ |inner ℝ v y| + e*‖y‖ := by
  have a (x : Space n) (hx : ‖x‖ ≤ e) :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
  rcases h with p|p
  · have h1 := a _ p
    rw [inner_sub_left] at h1
    have h2 := abs_add_le (inner ℝ u y-inner ℝ v y) (inner ℝ v y)
    rw [sub_add_cancel] at h2
    linarith
  · have h1 := a _ p
    rw [inner_add_left] at h1
    have h2 := abs_sub (inner ℝ u y+inner ℝ v y) (inner ℝ v y)
    rw [add_sub_cancel_right] at h2
    linarith

theorem common_controls (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ)
    (h : Common k norms e) :
    width k (curve (norms θ)) ≤ e ∧ leakage C (norms θ) ≤ 2*L*e := by
  obtain ⟨he,A,g⟩ := h
  constructor
  · apply below
    refine ⟨he,(coords n).toLinearMap.comp A,?_⟩
    intro t
    obtain ⟨v,hv⟩ := g t
    have eq (w : V k) : len (curve (norms θ) t - ((coords n).toLinearMap.comp A) w) =
        ‖norms θ t - A w‖ := by
      change len (coords n (norms θ t)-coords n (A w)) = _
      rw [← map_sub,norm_coords]
    unfold curve
    rw [norm_coords,(reg θ).unit,mul_one]
    rcases hv θ with p|p
    · exact ⟨v,(eq v).trans_le p⟩
    · refine ⟨-v,(eq (-v)).trans_le ?_⟩
      rwa [map_neg,sub_neg_eq_add]
  · apply (leakage_exact reg θ).1.2
    intro μ t x _
    obtain ⟨v,hv⟩ := g t
    let y := (C μ).op t x
    have rev : Aligned (A v) (norms μ t) e := by
      unfold Aligned
      rw [norm_sub_rev,add_comm]
      exact hv μ
    have u := aligned_dot (y := y) rev
    rw [show inner ℝ (norms μ t) y = 0 from (reg μ).normal t x,abs_zero,zero_add] at u
    have gain : ‖y‖ ≤ L*‖x‖ := (reg μ).gain t x
    exact (aligned_dot (hv θ)).trans (by
      change |inner ℝ (A v) y| + e*‖y‖ ≤ _
      linarith [mul_le_mul_of_nonneg_left gain he])

theorem common_lower (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ) (k : ℕ) :
    width k (curve (norms θ)) ≤ shared k norms ∧
    leakage C (norms θ) ≤ 2*L*shared k norms := by
  have ne : {e | Common k norms e}.Nonempty := by
    refine ⟨1,zero_le_one,0,fun t => ⟨0,fun μ => Or.inl ?_⟩⟩
    simp [(reg μ).unit]
  have hl := (reg θ).pos
  constructor
  · exact le_csInf ne fun _ h => (common_controls reg θ h).1
  · rw [mul_comm,← div_le_iff₀ (by positivity : 0 < 2*L)]
    apply le_csInf ne
    intro e h
    rw [div_le_iff₀ (by positivity : 0 < 2*L),mul_comm]
    exact (common_controls reg θ h).2

#print axioms align_angle
#print axioms common_upper
#print axioms common_lower
end
end Passive.Sensor
