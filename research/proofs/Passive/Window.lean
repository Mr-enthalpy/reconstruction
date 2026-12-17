import Passive.Gaps
import Passive.Rows
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity

/-! Real specialization. No completeness or algebraic hypotheses remain for ℝ. -/
namespace Passive.RealWindow
open Core

theorem complete_real : Core.Complete ℝ := by
  intro A ne bd
  let S : Set ℝ := {x | A x}
  have n : S.Nonempty := ne
  have b : BddAbove S := bd
  exact ⟨sSup S, fun _ h => le_csSup b h, fun _ h => csSup_le n h⟩

variable {d : ℕ} {B : ℝ → Prop} {l h ε r : ℝ}

theorem exact (hd : 0 < d) (pos : ∀ b, B b → 0 < b)
    (lo : 0 ≤ l) (lh : l ≤ h) (small : ∀ b, B b → 4*(b*h) ≤ 1) :
    Can (Window d B (Band l h) 0) r ↔ PairTest B l h 0 (2*r) :=
  exact_window complete_real hd pos lo lh small

theorem noisy (hd : 0 < d) (pos : ∀ b, B b → 0 < b)
    (lo : 0 ≤ l) (lh : l ≤ h) (small : ∀ b, B b → 4*(b*h) ≤ 1) (he : 0 ≤ ε) :
    (Can (Window d B (Band l h) ε) r → PairTest B l h (2*ε) (2*r)) ∧
    (PairTest B l h (8*ε) (2*r) → Can (Window d B (Band l h) ε) r) := by
  refine ⟨fun hcan => test_nec pos lo lh (mul_nonneg (by positivity) he)
    (lower hd he hcan), fun test => upper complete_real he ?_
    (test_suff pos lo (mul_nonneg (by positivity) he) test)⟩
  intro b t hb ht
  have bn := (pos b hb).le
  exact ⟨mul_nonneg bn (lo.trans ht.1),
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 bn)
      (by positivity)).trans (small b hb)⟩

theorem separate_or_touch (hd : 0 < d) (ha : 0 < l) (hh : 24*l ≤ 1) :
    Can (Window d separated (Band l (2*l)) 0) 0 ∧
    (Can (Window d touching (Band l (2*l)) 0) r ↔ l ≤ 2*r) := by
  refine ⟨?_, touching_limit complete_real ha le_rfl hd⟩
  simpa using isolated complete_real ha hh (le_refl (0:ℝ)) (by simpa using ha) d

#print axioms complete_real
#print axioms exact
#print axioms noisy
#print axioms separate_or_touch
end Passive.RealWindow
