import Passive.SweepMoment

namespace Passive.Sweep
noncomputable section
open Real Arc MeasureTheory
variable {u t : ℝ}

def distSq (t x : ℝ) := 1-2*t*x+t^2
def weight (u t : ℝ) := (1+t)/√(distSq t u)
def radial (u t : ℝ) := (1+t-√(distSq t u))/(1+t+√(distSq t u))

theorem dist_pos (ht : 0 ≤ t) (hi : t ≤ 1/4) (hu : u ≤ 1) : 0 < distSq t u := by
  unfold distSq
  nlinarith

theorem radial_bound (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1) :
    0 ≤ radial u t ∧ radial u t < 1 := by
  have p := dist_pos ht hi hu
  have g : √(distSq t u) ≤ 1+t := by
    rw [sqrt_le_iff]
    unfold distSq
    constructor <;> nlinarith
  unfold radial
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [sqrt_pos.mpr p])⟩

theorem rational (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1) (x : ℝ) :
    series (radial u t:ℂ) x =
      (1+t)*√(distSq t u)/distSq t (point (-1) u x) := by
  have p := dist_pos ht hi hu
  have g : point (-1) u x ≤ 1 := by
    unfold point
    nlinarith [cos_le_one x]
  have d := dist_pos ht hi g
  obtain ⟨v,w⟩ := radial_bound ht hi lu hu
  have h : 0 < 1-2*radial u t*cos x+radial u t^2 := by
    nlinarith [cos_le_one x,sq_pos_of_ne_zero (sub_ne_zero.mpr w.ne)]
  have e : series (radial u t:ℂ) x =
      (1-radial u t^2)/(1-2*radial u t*cos x+radial u t^2) := by
    rw [series,den,← Complex.ofReal_re ((1-radial u t^2)/(1-2*radial u t*cos x+radial u t^2))]
    push_cast
    rfl
  rw [e,div_eq_div_iff h.ne' d.ne']
  have q := sq_sqrt p.le
  let s := √(distSq t u)
  have ne : 1+t+s ≠ 0 := by unfold s; positivity
  unfold radial
  change (1-((1+t-s)/(1+t+s))^2)*_ = (1+t)*s*(1-2*((1+t-s)/(1+t+s))*_+((1+t-s)/(1+t+s))^2)
  field_simp
  change s^2 = distSq t u at q
  unfold point distSq at *
  linear_combination -2*(1+t)*s*(1+cos x)*q

theorem reciprocal (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1) :
    (∫ x, (1+t)*√(distSq t u)/distSq t (point (-1) u x.val) ∂angles) = 1 := by
  obtain ⟨v,w⟩ := radial_bound ht hi lu hu
  simp_rw [← rational ht hi lu hu]
  exact normalized (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v]; exact w)

#print axioms reciprocal
end
end Passive.Sweep
