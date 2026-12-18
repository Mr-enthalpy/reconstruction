import Passive.PixelRisk
import Passive.Rates

/-! Theorem 18 along arbitrary sequences of windows and readout budgets. -/
namespace Passive.Rates
noncomputable section
open Filter Sensor Kernel Leak
variable {k : ℕ → ℕ} {q r : ℝ}

theorem symmetric_rate {A J : ℕ → ℝ} {p s : ℝ}
    (hk : Tendsto k atTop atTop) (h : Rate k A q) (hp : 0 < p) (hs : 0 < s)
    (hn : ∀ i, 0 ≤ A i) (bounds : ∀ i, p * J i ≤ s * A i ∧ p * A i ≤ s * J i) :
    Rate k J q := by
  apply Rates.compare hk h hn (div_pos hp hs) (div_pos hs hp)
  intro i
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hs,le_div_iff₀ hp,
    mul_comm (J i) s,mul_comm (J i) p]
  exact (bounds i).symm

theorem width_rate {n : ℕ → ℕ} {I : Type} {η c l u : ℝ}
    (hk : Tendsto k atTop atTop) (F : ∀ i, V (n i) →ₗ[ℝ] V (n i))
    (v : ∀ i, V (n i)) (z : ℕ → I → ℝ)
    (hl : 0 < l) (hu : 0 < u) (bd : ∀ i, Bounds (F i) l u)
    (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (safe : ∀ i, η^2 * E (v i) ≤ c^2 * (1-η^2))
    (lim : Rate k (fun i => width (k i) (fun t => ray (n i) η (z i t))) q) :
    Rate k (fun i => width (k i) (fun t => F i (T η (v i) (ray (n i) η (z i t))))) q :=
  symmetric_rate hk lim (mul_pos hl (sub_pos.mpr ht)) (mul_pos hu (show 0 < 1+c by linarith))
    (fun _ => le_csInf ⟨1,feasible _ _⟩ fun _ h => h.1)
    (fun i => theorem18 hl hu (bd i) (v i) hi hc ht (safe i) _ _)

theorem pixel_limit {d n : ℕ → ℕ} {a b τ M η l u c : ℝ}
    {o : ∀ i, Fin (d i)} {C : ∀ i, Camera (d i) (n i)}
    {N : ∀ i, Ratios a b → Space (n i)} {h : ℕ → ℤ → ℝ}
    {F : ∀ i, V (n i) →ₗ[ℝ] V (n i)} {v : ∀ i, V (n i)}
    {z : ℕ → Ratios a b → ℝ} {ε : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (short : b-a ≤ 1)
    (reg : ∀ i, Regular (o i) (C i) (N i) τ M)
    (cols : ∀ i, WindowColumns (C i) η (h i) (z i))
    (hn : ∀ i, 2 ≤ n i) (dual : ∀ i, Dual (h i) (F i)) (sp : ∀ i, Spill (h i) (v i))
    (hl : 0 < l) (hu : 0 < u) (bd : ∀ i, Bounds (F i) l u)
    (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (safe : ∀ i, η^2 * E (v i) ≤ c^2 * (1-η^2))
    (lim : Rate k (fun i => width (k i) (fun t => ray (n i) η (z i t))) q)
    (er : Rate k ε r) (he : ∀ i, 0 ≤ ε i) :
    Rate k (fun i => risk (o i) (fun _ : Unit => C i) a b (ε i) (k i))
      (min 1 (max q r)) := by
  apply fixed_rate hk (reg 0).interval short reg _ er he
  apply symmetric_rate hk lim (mul_pos hl (sub_pos.mpr ht)) (mul_pos hu (show 0 < 1+c by linarith))
    (fun _ => le_csInf ⟨1,feasible _ _⟩ fun _ h => h.1)
  exact fun i => pixel_width (reg i) (cols i) (hn i) (dual i) (sp i)
    hl hu (bd i) hi hc ht (safe i) _

#print axioms width_rate
#print axioms pixel_limit
end
end Passive.Rates
