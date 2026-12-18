import Passive.Endpoint

namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r Δ R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

/-- Uniform bound on a cone tested one-sided around its anchored point.
This avoids any interior-ball constant depending on the number of pixels. -/
theorem cone_test {B : ℝ} (o : Fin d) (f : Space d →ₗ[ℝ] ℝ)
    (h : ∀ x, Valid o x → ‖x‖ ≤ 3/2 → |f x| ≤ B) (x : Space d)
    (hx : ∀ i, 0 ≤ x i) : |f x| ≤ 4*B*‖x‖ := by
  by_cases zero : x = 0
  · simp [zero]
  have hp := norm_pos_iff.mpr zero
  let c := 1/(2*‖x‖)
  have hc : 0 < c := by unfold c; positivity
  have norm : ‖source o + c • x‖ ≤ 3/2 := by
    apply (norm_add_le _ _).trans
    rw [source_norm,norm_smul_of_nonneg hc.le]
    have eq : c*‖x‖ = 1/2 := by unfold c; field_simp
    linarith
  have pos (i : Fin d) : 0 ≤ (c • x : Space d) i := mul_nonneg hc.le (hx i)
  have good : Valid o (source o + c • x) :=
    ⟨fun i => add_nonneg ((source_valid o).1 i) (pos i),
      (source_valid o).2.1.trans (le_add_of_nonneg_right (pos o)),by linarith⟩
  have one := h _ good norm
  have two := h _ (source_valid o) (by rw [source_norm];norm_num)
  rw [map_add,map_smul,smul_eq_mul] at one
  have eq : c * |f x| ≤ 2*B := by
    rw [← abs_of_pos hc,← abs_mul]
    have q := abs_sub (f (source o)+c*f x) (f (source o))
    rw [add_sub_cancel_left] at q
    linarith
  unfold c at eq
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at eq
  linarith

theorem visible_lower (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (loc : Local C θ a b τ L R δ) (vis : Exact C (norms θ) Δ)
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (hr : r ∈ radii o C a b ε k) : Δ ≤ 32*L*r := by
  obtain ⟨r0,A,ach⟩ := hr
  have bound : Δ ≤ 4*(Δ*R+4*L*r) := by
    apply vis.2
    intro μ t
    exact cone_test o ((innerₗ _ (norms θ t)).comp ((C μ).op t)) fun x hx hm =>
      test_bound reg loc vis.1 hΔ hε r0 ach μ t hx hm
  linarith [mul_le_mul_of_nonneg_left loc.small hΔ]

theorem optimal_upper (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (vis : Visible C (norms θ) Δ) (face : Facing o C (norms θ) τ)
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    τ*risk o C a b ε k ≤ 4*L*(width k (curve (norms θ))+ε+Δ) := by
  have ht := (reg θ).scale
  have hl := (reg θ).pos
  let J := risk o C a b ε k
  let N := norms θ
  have u : τ*J - 4*L*(ε+Δ) ≤ 4*L*width k (curve N) := by
    apply fit_inf (by positivity)
    rintro r ⟨hr,S,good⟩
    let A := (coords n).symm.toLinearMap.comp S
    have approx (t : Ratios a b) : ∃ v, ‖N t - A v‖ ≤ r := by
      obtain ⟨v,hv⟩ := good t
      refine ⟨v,?_⟩
      unfold curve at hv
      rw [norm_coords,show ‖N t‖ = 1 from (reg θ).unit t,mul_one] at hv
      rw [← norm_coords,map_sub]
      change len (coords n (N t)-coords n ((coords n).symm (S v))) ≤ r
      rw [LinearEquiv.apply_symm_apply]
      exact hv
    have bnd : J ≤ 4*L*(r+ε+Δ)/τ :=
      risk_le ⟨by positivity,A,visible_upper reg vis face hε hΔ hr approx⟩
    linarith [(le_div_iff₀ ht).mp bnd]
  unfold J N at u
  linarith

/-- The calibration term is the best bound on the normal leakage.
The raw operator diameter appears only in the neighborhood hypotheses. -/
theorem intrinsic (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (loc : Local C θ a b τ L R δ) (vis : Exact C (norms θ) Δ)
    (face : Facing o C (norms θ) τ) (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (short : b-a ≤ 1) :
    let S := min (b-a) (width k (curve (norms θ))+ε+Δ)
    let J := risk o C a b ε k
    τ*S/36 ≤ J ∧ J ≤ 4*L*S/τ := by
  have ht := (reg θ).scale
  have hl := (reg θ).pos
  have hab := (reg θ).interval
  let W := width k (curve (norms θ))
  constructor
  · apply le_csInf (show (radii o C a b ε k).Nonempty from ⟨_,prior hab.le⟩)
    intro r hr
    have w : τ*W ≤ 2*r := width_lower (reg θ) hε hr
    have c := visible_lower reg loc vis hΔ hε hr
    obtain ⟨r0,A,ach⟩ := hr
    have e := noise_lower (reg θ) hε ach
    change τ*min (b-a) (W+ε+Δ)/36 ≤ r
    rcases le_total ε 1 with h|h
    · rw [min_eq_right h] at e
      linarith [mul_le_mul_of_nonneg_left (min_le_right (b-a) (W+ε+Δ)) ht.le,
        mul_le_mul_of_nonneg_left c ht.le,mul_le_mul_of_nonneg_right (reg θ).weak r0]
    · rw [min_eq_left h] at e
      linarith [mul_le_mul_of_nonneg_left ((min_le_left (b-a) (W+ε+Δ)).trans short) ht.le]
  · rw [le_div_iff₀ ht,mul_comm]
    change τ*risk o C a b ε k ≤ 4*L*min (b-a) (W+ε+Δ)
    rcases le_total (b-a) (W+ε+Δ) with h|h
    · rw [min_eq_left h]
      have bnd : risk o C a b ε k ≤ (b-a)/2 := risk_le (prior hab.le)
      have u : τ ≤ 4*L := by linarith [(reg θ).large,(reg θ).room]
      linarith [mul_le_mul_of_nonneg_left bnd ht.le,
        mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hab.le),mul_pos ht (sub_pos.mpr hab)]
    · rw [min_eq_right h]
      exact optimal_upper reg vis.1 face hε hΔ

#print axioms cone_test
#print axioms visible_lower
#print axioms optimal_upper
#print axioms intrinsic
end
end Passive.Sensor
