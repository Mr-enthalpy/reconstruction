import Passive.MonicShift
import Passive.MonicEnvelope

namespace Passive.Monic
noncomputable section
open Arc Real
variable {a b z : ℝ} (l : 0 ≤ a) (h : a < b) (u : b ≤ 1)
include l u

theorem step (p : 0 < z) {n m : ℕ} (k : n ≤ m) :
    log (det h z (m+1))-log (det h z m) ≤ log (det h z (n+1))-log (det h z n) := by
  rw [← log_div (det_pos h z p _).ne' (det_pos h z p _).ne',
    ← log_div (det_pos h z p _).ne' (det_pos h z p _).ne']
  exact log_le_log (div_pos (det_pos h z p _) (det_pos h z p _)) (decreasing l h u p k)

theorem gap (p : 0 < z) {n m : ℕ} (k : n ≤ m) (j : ℕ) :
    log (det h z (m+j))-log (det h z m) ≤ log (det h z (n+j))-log (det h z n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    linarith [step l h u p (Nat.add_le_add_right k j)]

theorem midpoint (d m k : ℕ) (e : k ≤ d+2) :
    top h d k + top h (d+m+m) k ≤
      2*top h (d+m) k + 2*((d+m+2:ℕ):ℝ)*log 2 := by
  let z := (row (d+m) h 0 k)⁻¹
  have p : 0 < z := inv_pos.mpr (row_pos _ _ _ _)
  have g := gap l h u p (show d+2 ≤ d+m+2 by omega) m
  rw [show d+m+2+m=d+m+m+2 by omega,show d+2+m=d+m+2 by omega] at g
  have r := below h p (show k ≤ d+m+m+2 by omega)
  have f := below h p e
  have j := above h (show k ≤ d+m+2 by omega) (show z = _ from rfl)
  linarith

#print axioms midpoint
end
end Passive.Monic
