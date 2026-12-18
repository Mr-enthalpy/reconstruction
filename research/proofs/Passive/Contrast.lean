import Passive.TwoShapes

/-! Two harmonics, no estimate of the unknown subpixel response. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

def sideSum (μ : Measure ℝ) := power μ 1 + power μ (-1)
def delta (μ : Measure ℝ) (m : ℤ) := power μ (m+1)-power μ (m-1)

theorem center_pair (u : ℝ) :
    |light 1 u-light (-1) u| ≤ 2*|u| *(light 1 u+light (-1) u) ∧
    |fringe 0 u+(light 1 u+light (-1) u)| ≤ 2*u^2*(light 1 u+light (-1) u) := by
  have e := periodic 0 u
  norm_num at e
  let M := field (-1) u
  let N := field 1 u
  have eq : M+N = u*(M-N) := by unfold M N;linarith
  have dom : (M-N)^2 ≤ 2*(N^2+M^2) := by nlinarith [sq_nonneg (M+N)]
  have a : N^2-M^2 = -(M+N)*(M-N) := by ring
  have b : 2*M*N+(N^2+M^2) = (M+N)^2 := by ring
  simp only [light,fringe,zero_add,zero_sub]
  change |N^2-M^2| ≤ _ ∧ |2*M*N+(N^2+M^2)| ≤ _
  constructor
  · rw [a,eq,neg_mul]
    rw [show -(u*(M-N)*(M-N)) = -(u*(M-N)^2) by ring,abs_neg,abs_mul,
      abs_of_nonneg (sq_nonneg (M-N))]
    change _ ≤ 2*|u| *(N^2+M^2)
    linarith [mul_le_mul_of_nonneg_left dom (abs_nonneg u)]
  · rw [b,eq,abs_of_nonneg (sq_nonneg _),mul_pow]
    change _ ≤ 2*u^2*(N^2+M^2)
    linarith [mul_le_mul_of_nonneg_left dom (sq_nonneg u)]

theorem center_bounds (p : Supported μ h) :
    |delta μ 0| ≤ 2*h*sideSum μ ∧
    |interference μ 0+sideSum μ| ≤ 2*h^2*sideSum μ := by
  have s := (light_int (μ := μ) 1).add (light_int (-1))
  have nn (u : ℝ) : 0 ≤ light 1 u+light (-1) u := add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · have e := integral_bound ((light_int 1).sub (light_int (-1))) (s.const_mul (2*h))
      (p.box.mono fun u hu => (center_pair u).1.trans
        (mul_le_mul_of_nonneg_right (by linarith : 2*|u| ≤ 2*h) (nn u)))
    rw [integral_sub' (light_int _) (light_int _),integral_const_mul,
      integral_add' (light_int _) (light_int _)] at e
    simpa [delta,power,sideSum] using e
  · have m (u : ℝ) (hu : |u| ≤ h) : 2*u^2 ≤ 2*h^2 := by
      have q := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at q
      linarith
    have e := integral_bound ((fringe_int 0).add s) (s.const_mul (2*h^2))
      (p.box.mono fun u hu => (center_pair u).2.trans
        (mul_le_mul_of_nonneg_right (m u hu) (nn u)))
    rw [integral_add' (fringe_int _) s,integral_const_mul,integral_add' (light_int _)
      (light_int _)] at e
    exact e

theorem neighbor_bounds (p : Supported μ h) (hh : h ≤ 1/8) :
    1/2 ≤ |delta μ 1| ∧ |interference μ 1| ≤ 2*h := by
  constructor
  · have e := power_error p 0
    have f := power_error p 2
    norm_num [spike,weight] at e f
    have hp := (abs_nonneg _).trans (mean_le p)
    norm_num [delta]
    nlinarith [(moment_bounds p).2,(abs_le.mp e).1,(abs_le.mp f).2,
      neg_le_abs (power μ 2-power μ 0)]
  · have bound (u : ℝ) (hu : |u| ≤ h) : |fringe 1 u| ≤ 2*h := by
      have eq := periodic 1 u
      norm_num at eq
      have d : 1 ≤ u+2 := by linarith [(abs_le.mp hu).1]
      have k := congrArg abs eq
      simp only [abs_mul,abs_of_pos (by linarith : 0 < u+2)] at k
      have v : |field 2 u| ≤ h := by
        have b : |field 0 u| ≤ 1 := Real.abs_sinc_le_one _
        linarith [mul_le_of_le_one_right (abs_nonneg u) b,
          mul_le_mul_of_nonneg_right d (abs_nonneg (field 2 u))]
      have m : |field 0 u| ≤ 1 := Real.abs_sinc_le_one _
      norm_num [fringe,abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg (field 2 u)) m]
    simpa [interference] using integral_bound (fringe_int 1) (integrable_const (2*h))
      (p.box.mono bound)

theorem side_lower (p : Supported μ h) : (1/8)*second μ ≤ sideSum μ := by
  have e (u : ℝ) (hu : |u| ≤ h) : (1/8)*u^2 ≤ light 1 u + light (-1) u := by
    have q := hu.trans p.small
    have y := (abs_le.mp (central q)).1
    have g : 1/2 ≤ light 0 u := by nlinarith [sq_abs u,abs_nonneg u]
    have r : (u+1)^2 ≤ 4 := by nlinarith [(abs_le.mp q).1,(abs_le.mp q).2]
    have id := squared 1 u
    norm_num at id
    linarith [mul_le_mul_of_nonneg_right r (show 0 ≤ light 1 u from sq_nonneg _),
      mul_le_mul_of_nonneg_left g (sq_nonneg u),show 0 ≤ light (-1) u from sq_nonneg _]
  have f := integral_mono_ae ((moment_int p).const_mul (1/8:ℝ))
    ((light_int 1).add (light_int (-1))) (p.box.mono e)
  rw [integral_const_mul,integral_add' (light_int _) (light_int _)] at f
  exact f

#print axioms side_lower
#print axioms center_bounds
#print axioms neighbor_bounds
end
end Passive.Aperture
