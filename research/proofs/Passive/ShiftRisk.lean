import Passive.IdealProbes

/-! Endpoints a,b suffice. No test, normal, rank, or exact collision is
assumed in the risk theorem for a perturbed shift. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak Coherent
variable {Θ : Type} {d : ℕ} {a b τ L ε R δ ρ η : ℝ}
  {C : Θ → Camera (d+2) (d+3)} {θ : Θ}
  {P : Sheet Θ (d+2) (d+3) a b}
  {U W : Space (d+2) →ₗ[ℝ] Space (d+3)}

theorem endpoint_checks (rep : Represents P C L)
    {N : Ratios a b → Space (d+3)} (reg : Regular 0 (C θ) N τ L)
    (lo : 0 ≤ a) (hi : b ≤ 1/4) (cols : Columns U W)
    (hp : 0 ≤ ρ) (he : 0 ≤ η)
    (base : ∀ u : Ratios a b, Cap ((C θ).op u-(idealCamera (d+2)).op u) ρ)
    (cu : ∀ u, Cap (P.U u-U) η)
    (cv : ∀ u, Cap (P.V u-middle d u) η)
    (cw : ∀ u, Cap (P.W u-W) η)
    (budget : 4*(η+ρ*L*L) ≤ (b-a)/576) (i : Fin 3) :
    Checks P N a b (d+2) i := by
  have ht : testAt a b i ∈ Set.Icc a b := by
    unfold testAt
    split <;> exact ⟨by first | exact le_rfl | exact reg.interval.le,
      by first | exact le_rfl | exact reg.interval.le⟩
  let u : Ratios a b := ⟨_,ht⟩
  have h := ideal_ref (lo.trans u.property.1) (u.property.2.trans hi) (d+1)
  obtain ⟨hn,pos⟩ := scene_ok d i
  apply checks_of_perturbation rep reg u h.norm hn pos h.zero _ _ _ hp he
    (base u) (cu u) (cv u) (cw u) budget
  · simpa only [one_mul,zero_mul,add_zero] using ideal_test cols i a b 1 0 0
  · simpa only [one_mul,zero_mul,add_zero,zero_add] using ideal_test cols i a b 0 1 0
  · simpa only [one_mul,zero_mul,add_zero,zero_add] using ideal_test cols i a b 0 0 1

theorem shift_risk (rep : Represents P C L) (tight : Diameter P.distance δ)
    (lo : 0 ≤ a) (hi : b ≤ 1/4) (cols : Columns U W)
    (hp : 0 ≤ ρ) (he : 0 ≤ η) (small : ρ ≤ 1/100)
    (base : ∀ μ (u : Ratios a b), Cap ((C μ).op u-(idealCamera (d+2)).op u) ρ)
    (ed : ∀ μ, Cap ((C μ).slope-(idealCamera (d+2)).slope) (1/100))
    (cu : ∀ u, Cap (P.U u-U) η)
    (cv : ∀ u, Cap (P.V u-middle d u) η)
    (cw : ∀ u, Cap (P.W u-W) η)
    (budget : 4*(η+ρ*L*L) ≤ (b-a)/576)
    (ht : 0 < τ) (hl : 2 ≤ L) (room : 2*τ ≤ b-a) (short : τ*L*(2*L) ≤ 1/2)
    (radius : 0 ≤ R) (margin : 2*R ≤ b-a) (limit : R ≤ 1/8)
    (contract : invBound τ L*(L*(8*δ)+2*R*L) ≤ 1/2)
    (start : invBound τ L*(L*(8*δ)*2) ≤ R/2) :
    ∃ N : Θ → Ratios a b → Space (d+3),
      (∀ μ, Regular 0 (C μ) (N μ) τ L) ∧
      ∀ (θ : Θ) (k : ℕ) (ε : ℝ), 0 ≤ ε →
        let S := min 1 (width k (curve (N θ))+ε+δ)
        let J := risk 0 C a b ε k
        τ*(b-a)*S/98308 ≤ J ∧ J ≤ 32*L*S/τ := by
  have ek (μ : Θ) (u : Ratios a b) :
      Cap ((C μ).op u-(idealCamera (d+2)).op u) (1/100) :=
    fun x => (base μ u x).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  choose N reg using fun μ => regular_shift lo hi (ek μ) (ed μ) ht hl room short
  refine ⟨N,reg,?_⟩
  intro θ k ε hε
  have ab := (reg θ).interval
  obtain ⟨i,j,sep⟩ := choose_indices P lo ab hi (d+2)
  have ok := endpoint_checks rep (reg θ) lo hi cols hp he (base θ) cu cv cw budget
  exact equation39 rep reg tight hε (by linarith) radius margin limit contract start
    ab (by linarith) sep (ok i) (ok j) k

#print axioms endpoint_checks
#print axioms shift_risk
end
end Passive.Sensor
