import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact algebra of a localized resolvent test, and the absorption step.
No analyticity, contour integration or Toeplitz estimates are assumed here. -/
namespace Passive.Cutoff

/-- F-zG acts on the half axis. P is the finite cutoff, v a bilinear
left normal after zero extension. r solves the exterior resolvent problem. -/
theorem localized {𝕜 V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (F G P : V →ₗ[𝕜] V) (v : V →ₗ[𝕜] 𝕜) (z ζ : 𝕜) (e r : V)
    (he : P e = e) (hv : v e = 1) (hz : ∀ y, v ((F-z • G) (P y)) = 0)
    (hr : (ζ • G-F) r = e) :
    (ζ-z)*v (P (G r)) =
      1 + v (P ((F-z • G) r) - (F-z • G) (P r)) := by
  have c := congrArg (fun x => v (P x)) hr
  dsimp only at c
  rw [he,hv] at c
  rw [map_sub v,hz,sub_zero]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul] at c ⊢
  rw [← c]
  ring

/-- The two cutoff estimates absorb an error proportional to 1/d.
X is the norm of the unknown, Y that of its finite-section image. -/
theorem finite_inverse {X Y h d C D : ℝ}
    (hp : 0 < h) (hd : 0 < d) (hx : 0 ≤ X)
    (big : 4*C*D ≤ h*d)
    (cut : h*X ≤ 2*C*(Y + D*X/d)) :
    X ≤ 4*C*Y/h := by
  rw [le_div_iff₀ hp]
  have m := mul_le_mul_of_nonneg_right big hx
  have a : 2*C*(D*X/d) ≤ h*X/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith
  linarith

/-- L is the norm of one functional on bounded analytic tests.
No comparison of the individual coefficients with L is required. -/
theorem relative {L h C d A Y : ℝ} (hp : 0 < h) (hd : 0 < d) (hc : 0 < C)
    (hl : 0 ≤ L) (big : 2*A ≤ d*h^2)
    (tested : L ≤ C*Y/h + (A/(d*h^2))*L) :
    h*L/(2*C) ≤ Y := by
  have h2 : 0 < d*h^2 := by positivity
  have m : A/(d*h^2) ≤ 1/2 := (div_le_iff₀ h2).mpr (by linarith)
  have v : L/2 ≤ C*Y/h := by linarith [mul_le_mul_of_nonneg_right m hl]
  rw [le_div_iff₀ hp] at v
  rw [div_le_iff₀ (by linarith : 0 < 2*C)]
  linarith

#print axioms localized
#print axioms finite_inverse
#print axioms relative
end Passive.Cutoff
