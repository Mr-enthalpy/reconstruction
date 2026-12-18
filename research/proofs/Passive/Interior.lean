import Passive.Rates
import Passive.Spectral

/-! Finite interior ratios. The optical comparison to the generalized
eigenvalue and the continuous parts of the energy argument are inputs. -/
namespace Passive.Rates
noncomputable section
open Filter Real Core Sensor Kernel Leak Quantile
open scoped Topology

theorem interior {d n k : ℕ → ℕ} {a b τ M l u α D B r : ℝ}
    {o : ∀ i, Fin (d i)} {K : ∀ i, Camera (d i) (n i)}
    {N : ∀ i, Ratios a b → Space (n i)}
    {ε : ℕ → ℝ} {energyLimit : ℝ → ℝ} {L V : ℕ → ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (ha : 0 < α) (hb : α < 1)
    (ratio : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 α))
    (pos : ∀ i j, 0 < L i j) (order : ∀ i, Antitone (L i))
    (eight : ∀ i j, j ≤ n i →
      (generating (L i) (n i)).coeff j = ((n i).choose j : ℝ)*V i j)
    (asym : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => log (V i (j i))/(n i : ℝ)^2) atTop (𝓝 (-energyLimit t)))
    (hc : 0 ≤ B)
    (trial : ∀ t : ℝ, 0 < t → t < 1 →
      energyLimit t ≤ energyLimit α + D*(t-α) + B*(t-α)^2)
    (hl : 0 < l) (hu : 0 < u)
    (four : ∀ i, l*√(L i (k i)) ≤ width (k i) (curve (N i)) ∧
      width (k i) (curve (N i)) ≤ u*((k i : ℝ)*√(L i (k i))))
    (hab : a < b) (short : b-a ≤ 1)
    (reg : ∀ i, Regular (o i) (K i) (N i) τ M)
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    HasDerivAt energyLimit D α ∧
    Rate k (fun i => risk (o i) (fun _ : Unit => K i) a b (ε i) (k i))
      (min 1 (max (exp (-(D/(2*α)))) r)) := by
  obtain ⟨der,law⟩ := from_integrals hn pos order eight asym ha hb ratio hc trial
  have w := spectrum (L := fun i => L i (k i)) hk hp (fun i => pos i (k i)) law hl hu four
  exact ⟨der, fixed_rate hk hab short reg w er he⟩

#print axioms interior
end
end Passive.Rates
