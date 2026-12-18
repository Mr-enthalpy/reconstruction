import Passive.Refit

/-! Two arbitrary positive exposures. The statistic is homogeneous of
degree two in the direct channel and degree one in the mixed channel. -/
namespace Passive.Aperture
noncomputable section
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ} {Θ : Type}

def left (Y : ℤ → ℝ) := Y 0*Y (-1)-Y (-2)*Y 1
def right (Y : ℤ → ℝ) := Y 0*Y 1-Y 2*Y (-1)
def minor (Y : ℤ → ℝ) := (Y 0)^2-Y 2*Y (-2)
def contrast (Y I : ℤ → ℝ) := left Y*I 1+right Y*I (-1)-minor Y*I 0
def exposed (a : ℝ) (Y : ℤ → ℝ) (j : ℤ) := a*Y j

theorem homogeneous (Y I : ℤ → ℝ) (a b : ℝ) :
    contrast (exposed a Y) (exposed b I) = a^2*b*contrast Y I := by
  unfold contrast left right minor exposed
  ring

theorem erase (Y I : ℤ → ℝ) (a b c : ℝ) :
    contrast Y (fun j => a*Y (j-1)+b*Y (j+1)+c*I j) = c*contrast Y I := by
  norm_num [contrast,left,right,minor]
  ring

omit [IsProbabilityMeasure μ] in
theorem isolate (P : States Θ) (θ : Θ) :
    contrast (power μ) (image μ P θ) =
    P.q θ/(1+P.η θ)*contrast (power μ) (interference μ) := by
  have eq : image μ P θ = fun j => (1/(1+P.η θ))*power μ (j-1)+
      P.η θ/(1+P.η θ)*power μ (j+1)+P.q θ/(1+P.η θ)*interference μ j := by
    funext j
    unfold image
    ring
  rw [eq,erase]

omit [IsProbabilityMeasure μ] in
theorem nonneg_power (m : ℤ) : 0 ≤ power μ m := integral_nonneg fun _ => sq_nonneg _

theorem coefficients (p : Supported μ h) (hh : h ≤ 1/8) :
    3/4 ≤ minor (power μ) ∧
    |left (power μ)| + |right (power μ)| ≤ 2*sideSum μ := by
  have b := power_error p 0
  have c := power_error p 2
  have d := power_error p (-2)
  norm_num [weight,spike] at b c d
  have hp := (abs_nonneg _).trans (mean_le p)
  have r : second μ ≤ 1/64 := by nlinarith [(moment_bounds p).2]
  constructor
  · have u : power μ 2 ≤ 1/32 := by linarith [(abs_le.mp c).2]
    have v : power μ (-2) ≤ 1/32 := by linarith [(abs_le.mp d).2]
    have q : 7/8 ≤ power μ 0 := by linarith [(abs_le.mp b).1]
    unfold minor
    nlinarith [mul_le_mul u v (nonneg_power _) (by norm_num : (0:ℝ) ≤ 1/32)]
  · have aux (i j : ℤ) : |power μ i*power μ j| ≤ power μ j := by
      rw [abs_of_nonneg (mul_nonneg (nonneg_power _) (nonneg_power _))]
      exact mul_le_of_le_one_left (nonneg_power _) (power_le _)
    unfold left right sideSum
    linarith [abs_sub (power μ 0*power μ (-1)) (power μ (-2)*power μ 1),
      abs_sub (power μ 0*power μ 1) (power μ 2*power μ (-1)),
      aux 0 (-1),aux (-2) 1,aux 0 1,aux 2 (-1)]

theorem active_cross (p : Supported μ h) (hh : h ≤ 1/8) (j : ℤ) :
    |cross μ j| ≤ 7 := by
  have hp := (abs_nonneg _).trans (mean_le p)
  have pw : pairWeight j ≤ 2 := by unfold pairWeight;linarith [weight_le (j-1),weight_le (j+1)]
  have a := abs_sub (cross μ j-profile j) (-profile j)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at a
  linarith [profile_bound j,cross_error p j,mul_le_mul_of_nonneg_left pw hp]

theorem split_contrast (p : Supported μ h) :
    contrast (power μ) (interference μ)-minor (power μ)*sideSum μ =
      second μ*(left (power μ)*cross μ 1+right (power μ)*cross μ (-1)) -
      minor (power μ)*(interference μ 0+sideSum μ+mean μ*delta μ 0) := by
  unfold contrast
  rw [exact_cross p 1,exact_cross p (-1)]
  norm_num [left,right,minor,delta]
  ring

theorem robust_exposure (p : Supported μ h) (hh : h ≤ 1/8) :
    |contrast (power μ) (interference μ)-minor (power μ)*sideSum μ| ≤
      24*h^2*(minor (power μ)*sideSum μ) := by
  let M := minor (power μ)
  let S := sideSum μ
  have hp := (abs_nonneg _).trans (mean_le p)
  have ms : 3/4 ≤ M := (coefficients p hh).1
  have mn : 0 ≤ M := by linarith
  have sn : 0 ≤ S := add_nonneg (nonneg_power _) (nonneg_power _)
  have aux (x : ℝ) (j : ℤ) : |x*cross μ j| ≤ |x| * 7 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (active_cross p hh j) (abs_nonneg _)
  have l : |left (power μ)*cross μ 1+right (power μ)*cross μ (-1)| ≤ 14*S := by
    apply (abs_add_le _ _).trans
    unfold S
    linarith [aux (left (power μ)) 1,aux (right (power μ)) (-1),(coefficients p hh).2]
  have r : |interference μ 0+S+mean μ*delta μ 0| ≤ 4*h^2*S := by
    obtain ⟨b,c⟩ := center_bounds p
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    unfold S
    linarith [mul_le_mul (mean_le p) b (abs_nonneg _) hp]
  rw [split_contrast p]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (moment_bounds p).1,abs_of_nonneg mn]
  have a := mul_le_mul (moment_bounds p).2 l (abs_nonneg _) (sq_nonneg _)
  have b := mul_le_mul_of_nonneg_left r mn
  change _ ≤ 24*h^2*(M*S)
  linarith [mul_le_mul_of_nonneg_right ms (mul_nonneg (sq_nonneg h) sn),
    mul_nonneg (sq_nonneg h) sn]

theorem exposure_sign (p : Supported μ h) (hh : h ≤ 1/8) (pos : 0 < second μ)
    (P : States Θ) (θ : Θ) (he : 0 ≤ P.η θ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let D := contrast (exposed a (power μ)) (exposed b (image μ P θ))
    (D = 0 ↔ P.q θ = 0) ∧ (0 < D ↔ 0 < P.q θ) := by
  have hp := (abs_nonneg _).trans (mean_le p)
  have small : 24*h^2 < 1 := by nlinarith
  have sn : 0 < sideSum μ := by linarith [side_lower p]
  have mn : 0 < minor (power μ) := by linarith [(coefficients p hh).1]
  have nonzero : 0 < contrast (power μ) (interference μ) := by
    linarith [(abs_le.mp (robust_exposure p hh)).1,
      mul_lt_mul_of_pos_right small (mul_pos mn sn)]
  have den : 0 < 1+P.η θ := by linarith
  dsimp only
  rw [homogeneous,isolate]
  have gain : 0 < a^2*b := by positivity
  constructor
  · simp [mul_eq_zero,div_eq_zero_iff,den.ne',nonzero.ne',ha.ne',hb.ne']
  · rw [mul_pos_iff_of_pos_left gain,mul_pos_iff_of_pos_right nonzero,
      div_pos_iff_of_pos_right den]

#print axioms robust_exposure
#print axioms exposure_sign
#print axioms isolate
#print axioms coefficients
end
end Passive.Aperture
