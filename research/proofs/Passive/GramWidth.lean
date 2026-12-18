import Passive.Principal

namespace Passive.Principal
noncomputable section
open Sensor Leak Real
variable {I : Type} {n k : ℕ} {G : Space n →ₗ[ℝ] Space n}
  {P : I → Space n} {s : I → ℝ} {l u C : ℝ}

/-- Scale one gives absolute error, scale ‖P t‖ gives relative error. -/
def achievable (k : ℕ) (P : I → Space n) (s : I → ℝ) (r : ℝ) :=
  0 ≤ r ∧ ∃ A : V k →ₗ[ℝ] Space n, ∀ t, ∃ z, ‖P t - A z‖ ≤ r * s t

def radius (k : ℕ) (P : I → Space n) (s : I → ℝ) :=
  sInf {r | achievable k P s r}

theorem relative (k : ℕ) (P : I → Space n) :
    radius k P (fun t => ‖P t‖) = width k (fun t => coords n (P t)) := by
  unfold radius width
  congr 1
  ext r
  constructor
  · rintro ⟨hr,A,h⟩
    refine ⟨hr,(coords n).toLinearMap.comp A,fun t => ?_⟩
    obtain ⟨z,hz⟩ := h t
    refine ⟨z,?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_sub, norm_coords,norm_coords]
    exact hz
  · rintro ⟨hr,A,h⟩
    refine ⟨hr,(coords n).symm.toLinearMap.comp A,fun t => ?_⟩
    obtain ⟨z,hz⟩ := h t
    refine ⟨z,?_⟩
    dsimp only
    rw [← norm_coords,map_sub,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,← norm_coords (P t)]
    exact hz

theorem comparison (h : G.IsSymmetric) (hk : k < n)
    (hl : 0 < l) (hu : 0 < u) (sc : ∀ t, l ≤ s t ∧ s t ≤ u)
    (hc : 0 ≤ C)
    (mean : ∀ p : Space n, ∀ e : ℝ, (∀ t, |inner ℝ (P t) p| ≤ e) →
      inner ℝ p (G p) ≤ e^2)
    (eval : ∀ p : Space n, ∀ t, (inner ℝ (P t) p)^2 ≤ C * inner ℝ p (G p)) :
    let L := values h ⟨k,hk⟩
    √L / u ≤ radius k P s ∧ radius k P s ≤ √C * √L / l := by
  let L := values h ⟨k,hk⟩
  have top : achievable k P s (√C * √L / l) := by
    refine ⟨by positivity, columns (axes h) hk.le,fun t => ?_⟩
    have st := hl.trans_le (sc t).1
    apply (residual _ _ (by positivity)).mpr
    intro p hp
    have y := (eval p t).trans (mul_le_mul_of_nonneg_left (upper h hk p hp) hc)
    have lim : |inner ℝ (P t) p| ≤ √C * √L * ‖p‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,mul_pow,sq_sqrt hc,
        mul_assoc]
      have root : L ≤ (√L)^2 := by
        rcases le_total 0 L with hL|hL
        · exact (sq_sqrt hL).symm.le
        · exact hL.trans (sq_nonneg _)
      exact y.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right root (sq_nonneg _)) hc)
    apply lim.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left (sc t).1 (by positivity)
  refine ⟨le_csInf ⟨_,top⟩ ?_, csInf_le ⟨0,fun _ a => a.1⟩ top⟩
  rintro r ⟨hr,A,hA⟩
  obtain ⟨p,ne,z,large⟩ := missed h hk A
  have m := mean p (r*u*‖p‖) (fun t =>
    ((residual _ _ (mul_nonneg hr (hl.trans_le (sc t).1).le)).mp (hA t) p z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sc t).2 hr) (norm_nonneg _)))
  rw [mul_pow] at m
  rw [div_le_iff₀ hu,Real.sqrt_le_iff]
  exact ⟨mul_nonneg hr hu.le,le_of_mul_le_mul_right (large.trans m)
    (sq_pos_of_pos (norm_pos_iff.mpr ne))⟩

#print axioms relative
#print axioms comparison
end
end Passive.Principal
