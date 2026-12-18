import Passive.PhaseTest

/-! Distance to the whole family with vanishing real interference coefficient. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

def blend (Y : ℤ → ℝ) (v : ℝ) (j : ℤ) := (1-v)*Y (j-1)+v*Y (j+1)

theorem power_le (m : ℤ) : power μ m ≤ 1 := by
  have q := integral_mono (light_int (μ := μ) m) (integrable_const (1:ℝ)) (light_le m)
  simpa [power] using q

theorem ratio_bound (p : Supported μ h) (hh : h ≤ 1/8) :
    |delta μ 0/delta μ 1| ≤ 1 := by
  have hp := (abs_nonneg _).trans (mean_le p)
  have y : sideSum μ ≤ 2 := by unfold sideSum;linarith [power_le (μ := μ) 1,power_le (μ := μ) (-1)]
  have q := (neighbor_bounds p hh).1
  rw [abs_div,div_le_iff₀ (by linarith : 0 < |delta μ 1|)]
  linarith [(center_bounds p).1,mul_le_mul_of_nonneg_left y hp]

theorem phase_lower (P : States Θ) (θ : Θ) (he : 0 ≤ P.η θ)
    (p : Supported μ h) (hh : h ≤ 1/8) (v : ℝ) {e : ℝ} (en : 0 ≤ e)
    (test : ∀ j ∈ ({0,1} : Finset ℤ), |image μ P θ j-blend (power μ) v j| ≤ e) :
    |P.q θ/(1+P.η θ)| * second μ ≤ 20*e := by
  have hp := (abs_nonneg _).trans (mean_le p)
  have r := side_lower p
  have hn := (moment_bounds p).1
  by_cases pos : 0 < sideSum μ
  · let c := P.q θ/(1+P.η θ)
    let y := observed (power μ) (image μ P θ)
    have low : |c| *(4/5) ≤ |y| := by
      have ok : 4/5 ≤ correction μ := by nlinarith [(abs_le.mp (corr_bound p hh pos)).1]
      unfold y
      rw [statistic P θ he p hh pos,abs_mul]
      exact mul_le_mul_of_nonneg_left (ok.trans (le_abs_self _)) (abs_nonneg _)
    have b := (neighbor_bounds p hh).1
    have nz := abs_pos.mp (show 0 < |delta μ 1| by linarith)
    let E (j : ℤ) := image μ P θ j-blend (power μ) v j
    have eq : y*sideSum μ = (delta μ 0/delta μ 1)*E 1-E 0 := by
      have es : E 1 = image μ P θ 1-power μ 0-v*delta μ 1 := by
        unfold E blend delta;norm_num;ring
      have ez : E 0 = image μ P θ 0-power μ (-1)-v*delta μ 0 := by
        unfold E blend delta;norm_num;ring
      change (delta μ 0/sideSum μ*((image μ P θ 1-power μ 0)/delta μ 1) -
        (image μ P θ 0-power μ (-1))/sideSum μ)*sideSum μ = _
      rw [es,ez]
      have z := pos.ne'
      field_simp
      ring
    have m : |y| * sideSum μ ≤ 2*e := by
      rw [← abs_of_pos pos,← abs_mul,eq]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have e₁ : |E 1| ≤ e := test 1 (by simp)
      have e₀ : |E 0| ≤ e := test 0 (by simp)
      linarith [mul_le_mul (ratio_bound p hh) e₁ (abs_nonneg _) zero_le_one]
    change |c| * _ ≤ _
    linarith [mul_le_mul_of_nonneg_left r (abs_nonneg c),
      mul_le_mul_of_nonneg_right low pos.le]
  · have eq : second μ = 0 := by linarith
    rw [eq,mul_zero];positivity

theorem weight_le (m : ℤ) : weight m ≤ 1 := by
  by_cases k : m = 0
  · simp [k,weight]
  rw [weight,if_neg k,one_div]
  have e : 1 ≤ (m:ℝ)^2 := by nlinarith [integer_gap k,sq_abs (m:ℝ)]
  exact inv_le_one_of_one_le₀ e

theorem phase_upper (P : States Θ) (θ : Θ) (he : 0 ≤ P.η θ)
    (p : Supported μ h) (hh : h ≤ 1/8) (j : ℤ) :
    let c := P.q θ/(1+P.η θ)
    let v := P.η θ/(1+P.η θ)-mean μ*c
    |image μ P θ j-blend (power μ) v j| ≤ 7*(|c| * second μ) := by
  intro c v
  have hp := (abs_nonneg _).trans (mean_le p)
  have pw : pairWeight j ≤ 2 := by unfold pairWeight;linarith [weight_le (j-1),weight_le (j+1)]
  have q : |cross μ j| ≤ 7 := by
    have a := abs_sub (cross μ j-profile j) (-profile j)
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at a
    linarith [profile_bound j,cross_error p j,mul_le_mul_of_nonneg_left pw hp]
  have eq : image μ P θ j-blend (power μ) v j = c*second μ*cross μ j := by
    have b := linear_shape (μ := μ) P θ j he
    rw [exact_cross p j,delta] at b
    unfold blend v c
    linarith
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (moment_bounds p).1,mul_comm (7:ℝ)]
  exact mul_le_mul_of_nonneg_left q (mul_nonneg (abs_nonneg _) (moment_bounds p).1)

#print axioms phase_lower
#print axioms phase_upper
end
end Passive.Aperture
