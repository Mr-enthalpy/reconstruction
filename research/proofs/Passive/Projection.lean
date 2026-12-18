import Passive.Equation39

/-! Sufficient operator norm estimates for the six scalar tests. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak Coherent
variable {Θ : Type} {d n k : ℕ} {a b τ L ε R δ s t : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

variable {ρ η : ℝ} {K : Camera d n} {N : Ratios a b → Space n}

theorem transfer_component (reg : Regular o K N τ L) (u : Ratios a b)
    {w : Space n} (hw : ‖w‖ ≤ 2)
    {K₀ : Space d →ₗ[ℝ] Space n} (ann : ∀ x, inner ℝ w (K₀ x) = 0)
    (close : Cap (K.op u-K₀) ρ) (hp : 0 ≤ ρ)
    {T T₀ : Space d →ₗ[ℝ] Space n} (cap : Cap T L)
    (adj : Cap (T-T₀) η) (he : 0 ≤ η) {x : Space d} (hx : ‖x‖ ≤ 2) :
    |inner ℝ w (T₀ x) - inner ℝ w (N u)*inner ℝ (N u) (T x)| ≤
      4*(η+ρ*L*L) := by
  let z := offLine (T x) (N u)
  have hz : inner ℝ (N u) z = 0 := off_normal _ _ (reg.unit u)
  have hl := reg.pos
  have zn : ‖z‖ ≤ L*2 := by
    have h : ‖z‖ ≤ ‖T x‖ := by
      by_cases h : z = 0
      · rw [h,norm_zero]; exact norm_nonneg _
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
      rw [← pow_two,← real_inner_self_eq_norm_sq,show inner ℝ z z = inner ℝ (T x) z
        from off_eq _ _ z hz]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    exact h.trans ((cap x).trans (mul_le_mul_of_nonneg_left hx hl.le))
  obtain ⟨B,hB,solve⟩ := reg.inverse u
  have bound : |inner ℝ w z| ≤ 2*(ρ*(L*(L*2))) := by
    have e := abs_real_inner_le_norm w ((K.op u-K₀) (B z))
    have p := (close (B z)).trans (mul_le_mul_of_nonneg_left
      ((hB z).trans (mul_le_mul_of_nonneg_left zn hl.le)) hp)
    have r := e.trans (mul_le_mul hw p (norm_nonneg _) (by norm_num))
    rw [LinearMap.sub_apply,solve _ hz,inner_sub_right,ann,sub_zero] at r
    exact r
  have diff := (abs_real_inner_le_norm w ((T-T₀) x)).trans
    (mul_le_mul hw ((adj x).trans (mul_le_mul_of_nonneg_left hx he))
      (norm_nonneg _) (by norm_num))
  rw [LinearMap.sub_apply,inner_sub_right] at diff
  unfold z offLine at bound
  rw [inner_sub_right,real_inner_smul_right] at bound
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  obtain ⟨le,ge⟩ := abs_le.mp diff
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem checks_of_perturbation {P : Sheet Θ d n a b} {m : ℕ} {i : Fin 3}
    (rep : Represents P C L) (reg : Regular o (C θ) N τ L)
    (u : Ratios a b) {w : Space n} (hw : ‖w‖ ≤ 2)
    {x : Space d} (hx : ‖x‖ ≤ 2) (pos : ∀ j, 0 ≤ x j)
    {K₀ U₀ V₀ W₀ : Space d →ₗ[ℝ] Space n} (ann : ∀ y, inner ℝ w (K₀ y) = 0)
    (eu : ideal s t m i 1 0 0 = inner ℝ w (U₀ x))
    (ev : ideal s t m i 0 1 0 = inner ℝ w (V₀ x))
    (ew : ideal s t m i 0 0 1 = inner ℝ w (W₀ x))
    (hp : 0 ≤ ρ) (he : 0 ≤ η)
    (base : Cap ((C θ).op u-K₀) ρ)
    (cu : Cap (P.U u-U₀) η) (cv : Cap (P.V u-V₀) η) (cw : Cap (P.W u-W₀) η)
    (budget : 4*(η+ρ*L*L) ≤ (t-s)/576) : Checks P N s t m i := by
  refine ⟨u,x,inner ℝ w (N u),pos,hx,?_,?_,?_,?_⟩
  · have h := abs_real_inner_le_norm w (N u)
    rw [reg.unit,mul_one] at h
    exact h.trans hw
  · rw [eu]
    exact (transfer_component reg u hw ann base hp (rep.caps u).1 cu he hx).trans budget
  · rw [ev]
    exact (transfer_component reg u hw ann base hp (rep.caps u).2.1 cv he hx).trans budget
  · rw [ew]
    exact (transfer_component reg u hw ann base hp (rep.caps u).2.2 cw he hx).trans budget

#print axioms checks_of_perturbation
end
end Passive.Sensor
