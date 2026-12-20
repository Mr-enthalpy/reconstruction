import Passive.Toeplitz.ToeplitzRays

namespace Passive.Toeplitz
noncomputable section
open Real

namespace Gauge

def BoundaryEq (G H : Gauge) : Prop :=
  ∀ z : ℂ, z ≠ 0 → (G.ρ z = 1 ↔ H.ρ z = 1)

theorem positive (G : Gauge) {z : ℂ} (hz : z ≠ 0) : 0 < G.ρ z := by
  have h := G.bound z
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  nlinarith [G.rp]

theorem rho_eq_of_boundary (G H : Gauge) (eq : BoundaryEq G H) :
    G.ρ = H.ρ := by
  funext z
  by_cases hz : z = 0
  · subst z
    rw [G.zero, H.zero]
  · have gp : 0 < G.ρ z := G.positive hz
    let u : ℂ := ((G.ρ z)⁻¹ : ℝ) * z
    have un : u ≠ 0 := by
      intro hu
      apply hz
      apply (mul_eq_zero.mp hu).resolve_left
      exact_mod_cast inv_ne_zero (ne_of_gt gp)
    have gu : G.ρ u = 1 := by
      change G.ρ (((G.ρ z)⁻¹ : ℝ) * z) = 1
      rw [G.scale _ (inv_nonneg.mpr gp.le)]
      field_simp
    have hu : H.ρ u = 1 := (eq u un).mp gu
    have hs : H.ρ u = (G.ρ z)⁻¹ * H.ρ z := by
      change H.ρ (((G.ρ z)⁻¹ : ℝ) * z) = _
      rw [H.scale _ (inv_nonneg.mpr gp.le)]
    have hmul : H.ρ z = G.ρ z * H.ρ u := by
      rw [hs]
      field_simp
    rw [hu] at hmul
    simpa using hmul.symm

def loosen (G : Gauge) (p r : ℝ) (hp : G.P ≤ p) (hr : G.R ≤ r) : Gauge where
  ρ := G.ρ
  P := p
  R := r
  pp := lt_of_lt_of_le G.pp hp
  rp := lt_of_lt_of_le G.rp hr
  lip := fun u v => (G.lip u v).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  bound := fun u => (G.bound u).trans (mul_le_mul_of_nonneg_right hr (G.nn u))
  scale := G.scale

theorem loosen_same_level (G : Gauge) (p r : ℝ) (hp : G.P ≤ p) (hr : G.R ≤ r)
    (τ : ℝ) (z : ℂ) :
    (loosen G p r hp hr).ρ z < 1-τ ↔ G.ρ z < 1-τ := by
  rfl

theorem loosen_same_region (G : Gauge) (p r : ℝ) (hp : G.P ≤ p) (hr : G.R ≤ r)
    (τ : ℝ) :
    (loosen G p r hp hr).region τ = G.region τ := by
  ext z
  exact G.loosen_same_level p r hp hr τ z

theorem certificates_not_identifiable (G : Gauge) (p r : ℝ)
    (hp : G.P ≤ p) (hr : G.R ≤ r) :
      (loosen G p r hp hr).ρ = G.ρ := by
  rfl

end Gauge
end
end Passive.Toeplitz
