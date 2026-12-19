import Passive.OvalDeform

namespace Passive.Ellipse
noncomputable section
open Real
variable {e s t : ℝ}

def delta (e s t : ℝ) :=
  block e s t 1 * block e s t (e^2) * slope e s t -
  block e s t e * (1-move e s*move e t)

theorem cancellation (a : Range e s) (b : Range e t) :
    |delta e s t| ≤ 912*e^3 := by
  have l := a.lo
  have h := a.unit
  have f := (numerator_exp a b).mul (slope_exp a b) l h
  have j := (const_exp e (by norm_num : |(1:ℝ)| ≤ 1)).sub ((move_exp a).mul (move_exp b) l h)
  have g := (denominator_exp a b).mul j l h
  have k : Expansion e (block e s t e * (1-move e s*move e t))
      ((1-s*t)*1) ((1-s*t)*(-cubic s t)+(s^2+t^2)*1)
      ((1-s*t)*(2+fifth s t)+(s^2+t^2)*(-cubic s t)+(-2-s*t-(1-s*t)*s*t)*1)
      (8*(1+5*5)) := by
    unfold cubic fifth
    convert g using 1 <;> ring
  unfold delta
  convert deviation l f k using 1
  norm_num

theorem log_bound {x y : ℝ} (a : 1/4 ≤ x) (b : 1/4 ≤ y) :
    |log x-log y| ≤ 4*|x-y| := by
  have f (u v : ℝ) (p : 1/4 ≤ u) (q : 1/4 ≤ v) : log u-log v ≤ 4*|u-v| := by
    have l : 0 < u := by linarith
    have h : 0 < v := by linarith
    rw [← log_div l.ne' h.ne']
    refine (log_le_sub_one_of_pos (div_pos l h)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left q (abs_nonneg (u-v)),le_abs_self (u-v)]
  have m := f y x b a
  rw [abs_sub_comm y x] at m
  exact abs_le.mpr ⟨by linarith,f _ _ a b⟩

def pulled (e s t : ℝ) := log ((1-move e s*move e t)/slope e s t)

theorem compare (a : Range e s) (b : Range e t) :
    |regular e s t 1 - pulled e s t| ≤ 3649*e^3 := by
  have r (v) (p : 0 ≤ v) (q : v ≤ 1) := block_pos a b p q
  have A := r 1 zero_le_one le_rfl
  have B := r (e^2) (sq_nonneg _) (pow_le_one₀ a.lo a.unit)
  have C := r e a.lo a.unit
  have D := slope_pos a b
  have F : 3/4 ≤ 1-move e s*move e t := by
    linarith [mul_le_mul (move_range a).2 (move_range b).2 (move_range b).1 (by norm_num)]
  have G := mul_le_mul A B (by norm_num) (by linarith)
  have j := log_bound
    (show 1/4 ≤ block e s t 1 * block e s t (e^2) * slope e s t by
      linarith [mul_le_mul G D (by norm_num) (by linarith)])
    (show 1/4 ≤ block e s t e * (1-move e s*move e t) by
      linarith [mul_le_mul C F (by norm_num) (by linarith)])
  have h : |log (ratio e s t)-pulled e s t| ≤ 4*|delta e s t| := by
    rw [ratio,pulled,log_div (by linarith) (by linarith),log_div (by linarith) (by linarith),
      show ∀ a b c d : ℝ, a-b-(c-d) = a+d-(b+c) by intros; ring,
      ← log_mul (by linarith) (by linarith),← log_mul (by linarith) (by linarith)]
    exact j
  apply (abs_sub_le _ (log (ratio e s t)) _).trans
  linarith only [h,cancellation a b,three a b,pow_nonneg a.lo 3]

#print axioms cancellation
#print axioms compare
end
end Passive.Ellipse
