import Passive.Readout
import Passive.Probes

/-! The numerator in (38), in a two-parameter affine plane. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak Coherent
variable {Θ : Type} {d n k : ℕ} {a b τ L ε R δ s t : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

structure Sheet (Θ : Type) (d n : ℕ) (a b : ℝ) where
  α : Θ → ℝ
  q : Θ → ℝ
  l : ℝ
  κ : ℝ
  r : ℝ
  S : Ratios a b → Space d →ₗ[ℝ] Space n
  U : Ratios a b → Space d →ₗ[ℝ] Space n
  V : Ratios a b → Space d →ₗ[ℝ] Space n
  W : Ratios a b → Space d →ₗ[ℝ] Space n

variable (P : Sheet Θ d n a b)

def Sheet.distance (μ ν : Θ) :=
  let A := P.α μ-P.α ν
  let Q := P.q μ-P.q ν
  size A (P.l*A-P.κ*Q) (P.r*Q)

structure Represents (C : Θ → Camera d n) (L : ℝ) : Prop where
  scale : ∀ μ, 1/2 ≤ 1+P.α μ ∧ 1+P.α μ ≤ 2
  caps : ∀ u, Cap (P.U u) L ∧ Cap (P.V u) L ∧ Cap (P.W u) L
  equation : ∀ μ (u : Ratios a b) (x : Space d),
    (1+P.α μ) • (C μ).op u x = P.S u x + P.α μ • P.U u x +
      (P.l*P.α μ-P.κ*P.q μ) • P.V u x + (P.r*P.q μ) • P.W u x

variable {P}
theorem difference (rep : Represents P C L) (μ ν : Θ) (u : Ratios a b) (x : Space d) :
    let A := P.α μ-P.α ν
    let Q := P.q μ-P.q ν
    (1+P.α μ) • (C μ).op u x - (1+P.α ν) • (C ν).op u x =
      A • P.U u x + (P.l*A-P.κ*Q) • P.V u x + (P.r*Q) • P.W u x := by
  dsimp only
  rw [rep.equation,rep.equation,show P.l*(P.α μ-P.α ν)-P.κ*(P.q μ-P.q ν) =
    P.l*P.α μ-P.κ*P.q μ-(P.l*P.α ν-P.κ*P.q ν) by ring,mul_sub P.r]
  simp only [sub_smul]
  abel

theorem sheet_near (rep : Represents P C L) (reg : Regular o (C θ) (norms θ) τ L)
    (tight : Diameter P.distance δ) : Near C θ a b L (8*δ) := by
  intro μ u x
  let A := P.α μ-P.α θ
  let Q := P.q μ-P.q θ
  let B := P.l*A-P.κ*Q
  let H := P.r*Q
  have bound : size A B H ≤ δ := tight.1 μ θ
  obtain ⟨ha,hh⟩ := max_le_iff.mp bound
  obtain ⟨hb,hg⟩ := max_le_iff.mp hh
  have hd := (abs_nonneg _).trans ha
  have sc := (rep.scale μ).1
  have eq : (1+P.α μ) • ((C μ).op u x - (C θ).op u x) =
      A • P.U u x + B • P.V u x + H • P.W u x - A • (C θ).op u x := by
    have q : 1+P.α μ = (1+P.α θ)+A := by unfold A;ring
    rw [smul_sub,← difference rep μ θ u x,sub_sub,
      show (1+P.α θ) • (C θ).op u x + A • (C θ).op u x =
        (1+P.α μ) • (C θ).op u x by rw [← add_smul,← q]]
  have single {c : ℝ} (hc : |c| ≤ δ) {T : Space d →ₗ[ℝ] Space n} (cap : Cap T L) :
      ‖c • T x‖ ≤ δ*(L*‖x‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hc (cap x) (norm_nonneg _) hd
  have h := norm_sub_le (A • P.U u x + B • P.V u x + H • P.W u x) (A • (C θ).op u x)
  rw [← eq,norm_smul_of_nonneg (by linarith : 0 ≤ 1+P.α μ)] at h
  obtain ⟨p,q,z⟩ := rep.caps u
  rw [LinearMap.sub_apply]
  linarith [single ha p,single hb q,single hg z,single ha (reg.gain u),
    norm_add_le (A • P.U u x + B • P.V u x) (H • P.W u x),
    norm_add_le (A • P.U u x) (B • P.V u x),
    mul_le_mul_of_nonneg_right sc (norm_nonneg ((C μ).op u x - (C θ).op u x))]

#print axioms sheet_near
end
end Passive.Sensor
