import Passive.NodeSweep

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Arc Set Long
variable {a b L : ℝ} {k m : ℕ}

def budget (a b L : ℝ) := 5/3 * (2*√(2/(b-a))) + L*2

theorem absorb (D : ℝ) : ∃ p : ℕ, ∀ k : ℕ, 0 < k → D ≤ ((k:ℝ)+1)^p := by
  obtain ⟨p,h⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  exact ⟨p,fun k hk => h.le.trans (pow_le_pow_left₀ (by norm_num)
    (by have u : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith) _)⟩

theorem uniform_cost (a b : ℝ) (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ k m : ℕ, 0 < k → (k:ℝ)+m ≤ L*k →
      let T := loss (costBound a b k m*√2)
      let P := ((k:ℝ)+1)^p
      ((k:ℝ)+1)*T ≤ P ∧ ((m:ℝ)+1)*√((k:ℝ)+1+m)*T ≤ P := by
  let D := budget a b L
  let B := exp 2 * (4*(D*√2+1))^12
  obtain ⟨p,hp⟩ := absorb (L^2 * B)
  refine ⟨p+14,fun k m hk h => ?_⟩
  have l : 0 < L := by linarith
  have g : 0 ≤ D := by unfold D budget; positivity
  have c : costBound a b k m ≤ D*k := by
    unfold costBound D budget
    linarith
  let X := (k:ℝ)+1
  let T := loss (costBound a b k m*√2)
  have xn : 1 ≤ X := by unfold X; simp
  have u : T ≤ B*X^12 := by
    unfold T B loss
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply pow_le_pow_left₀ (by unfold costBound; positivity)
    unfold X
    linarith [mul_le_mul_of_nonneg_right c (sqrt_nonneg 2),mul_nonneg g (sqrt_nonneg 2)]
  have a₁ : X ≤ L*X := le_mul_of_one_le_left (by linarith) hL
  have a₂ : (k:ℝ)+1+m ≤ L*X := by unfold X; linarith
  have a₃ : √((k:ℝ)+1+m) ≤ L*X := by
    apply le_trans _ a₂
    nlinarith [sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1+m)]
  have e : L*X*(L*X)*T ≤ X^(p+14) := by
    calc
      _ ≤ L*X*(L*X)*(B*X^12) := mul_le_mul_of_nonneg_left u (mul_self_nonneg _)
      _ = L^2*B*X^14 := by ring
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (hp k hk) (by unfold X; positivity)
  have pos : 0 ≤ T := by unfold T loss; positivity
  constructor
  · apply le_trans _ e
    apply mul_le_mul_of_nonneg_right _ pos
    exact a₁.trans (le_mul_of_one_le_right (by linarith) (xn.trans a₁))
  · apply le_trans _ e
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) a₃
      (sqrt_nonneg _) (by linarith)) pos

#print axioms uniform_cost
end
end Passive.Nodes
