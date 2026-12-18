import Passive.Fringe

/-! Pointwise bounds before averaging. Separate the two resonant indices. -/
namespace Passive.Aperture
noncomputable section
open Finset
variable {u h s : ℝ} {j : ℤ}

theorem integer_gap (p : j ≠ 0) : (1:ℝ) ≤ |(j:ℝ)| := by
  rcases lt_or_gt_of_ne p with a|a
  · exact (show (1:ℝ) ≤ -(j:ℝ) by exact_mod_cast (show 1 ≤ -j by omega)).trans
      (neg_le_abs _)
  · exact (show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega)).trans (le_abs_self _)

theorem side_light (p : j ≠ 0) (hu : |u| ≤ 1/4) :
    light j u ≤ 4*weight j*u^2 := by
  have g := integer_gap p
  have k : 0 < (j:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast p)
  have a := abs_sub (u+(j:ℝ)) u
  rw [add_sub_cancel_left] at a
  have b : |(j:ℝ)| ≤ 2*|u+j| := by linarith
  have q : (j:ℝ)^2 ≤ 4*(u+j)^2 := by
    have z := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs,mul_pow,sq_abs] at z
    linarith
  unfold weight
  rw [if_neg p,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ k]
  have nonneg : 0 ≤ light j u := sq_nonneg _
  have sc := squared j u
  linarith [mul_le_mul_of_nonneg_right q nonneg,
    mul_le_mul_of_nonneg_left (light_le 0 u) (sq_nonneg u)]

theorem point_light (j : ℤ) (hu : |u| ≤ 1/4) :
    |light j u-spike j| ≤ 8*weight j*u^2 := by
  by_cases p : j = 0
  · subst j
    simpa [spike,weight] using central hu
  unfold spike
  rw [if_neg p,sub_zero,abs_of_nonneg (show 0 ≤ light j u from sq_nonneg _)]
  linarith [side_light p hu,mul_nonneg (weight_pos j).le (sq_nonneg u)]

def flux (s : ℝ) (j : ℤ) (u : ℝ) := (u+j-s)*light j u
def reciprocal (j : ℤ) : ℝ := 1/(j:ℝ)

theorem tail_identity (p : j ≠ 0) (s u : ℝ) :
    flux s j u - u^2*light 0 u*reciprocal j =
      -(u+s+u^2/(j:ℝ))*light j u := by
  have nz : (j:ℝ) ≠ 0 := by exact_mod_cast p
  unfold flux reciprocal
  rw [← squared j u]
  field_simp
  ring

theorem point_flux (j : ℤ) (hu : |u| ≤ h) (hs : |s| ≤ h) (hh : h ≤ 1/4) :
    |flux s j u - (u-s)*spike j - u^2*light 0 u*reciprocal j| ≤
      16*h*weight j*u^2 := by
  have hp := (abs_nonneg _).trans hu
  have b : u^2 ≤ h := by nlinarith [sq_abs u,abs_nonneg u]
  by_cases p : j = 0
  · subst j
    have m := (abs_sub u s).trans (add_le_add hu hs)
    have q := mul_le_mul m (central (hu.trans hh)) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at q
    simp only [flux,spike,reciprocal,weight,if_true,Int.cast_zero,add_zero,mul_one,
      div_zero,mul_zero,sub_zero,← mul_sub_one]
    linarith
  rw [spike,if_neg p,mul_zero,sub_zero,tail_identity p]
  have c : |u^2/(j:ℝ)| ≤ h := by
    rw [abs_div,abs_of_nonneg (sq_nonneg _)]
    exact (div_le_self (sq_nonneg _) (integer_gap p)).trans b
  have m : |u+s+u^2/(j:ℝ)| ≤ 3*h :=
    (abs_add_le _ _).trans (by linarith [abs_add_le u s])
  have a : 0 ≤ light j u := sq_nonneg _
  rw [abs_mul,abs_neg,abs_of_nonneg a]
  have w := weight_pos j
  linarith [mul_le_mul m (side_light p (hu.trans hh)) a (by positivity),
    show 0 ≤ h*weight j*u^2 by positivity]

#print axioms point_light
#print axioms point_flux
end
end Passive.Aperture
