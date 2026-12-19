import Passive.SweepTransport
import Passive.SweepRational

namespace Passive.Sweep
noncomputable section
open Real Arc Set MeasureTheory
variable {u t x : ℝ}

def free (u t x : ℝ) := weight u t * (2*t) / distSq t x * edge u x
def kept (u t x : ℝ) := weight u t - free u t x

theorem edge_bound (hu : u ≤ 1) (hx : x ≤ 1) : edge u x ≤ 1-x := by
  have p := sub_nonneg.mpr hx
  rw [edge,sqrt_le_iff, sq]
  exact ⟨p,mul_le_mul_of_nonneg_left (max_le (by linarith) p) p⟩

theorem positive (ht : 0 ≤ t) (hi : t ≤ 1/4) (hu : u ≤ 1) (hx : x ≤ 1) :
    0 ≤ free u t x ∧ 0 < kept u t x := by
  have a := dist_pos ht hi hu
  have h := dist_pos ht hi hx
  have p : 0 < weight u t := div_pos (by positivity) (sqrt_pos.mpr a)
  refine ⟨by unfold free edge; positivity,?_⟩
  rw [kept,sub_pos,free,div_mul_eq_mul_div,div_lt_iff₀ h,mul_assoc]
  apply mul_lt_mul_of_pos_left _ p
  unfold distSq
  nlinarith [mul_le_mul_of_nonneg_left (edge_bound hu hx) ht]

theorem pt (lu : -1 ≤ u) (hu : u ≤ 1) (x : ℝ) : point (-1) u x ≤ 1 := by
  unfold point
  nlinarith [cos_le_one x]

theorem free_test (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (cos x.val) * free u t (cos x.val) ∂angles) =
    ∫ x, g (point (-1) u x.val) * (weight u t - series (radial u t:ℂ) x.val) ∂angles := by
  let f := fun y => g y * (weight u t * (2*t) / distSq t (min y 1))
  have cf : Continuous f := by
    unfold f
    exact hg.mul (continuous_const.div (by unfold distSq; fun_prop)
      (fun y => (dist_pos ht hi (min_le_right y 1)).ne'))
  apply Eq.trans _ ((transport lu hu f cf).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [f,min_eq_left (cos_le_one _),free,mul_assoc]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have p := pt lu hu x.val
    have q := dist_pos ht hi p
    have e := dist_pos ht hi hu
    dsimp only [f]
    rw [min_eq_left p,rational ht hi lu hu,weight]
    have s := sqrt_pos.mpr e
    field_simp
    rw [sq_sqrt e.le]
    unfold distSq
    ring

theorem free_mass (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1) :
    (∫ x, free u t (cos x.val) ∂angles) = weight u t-1 := by
  have m := free_test ht hi lu hu (fun _ => 1) continuous_const
  simp only [one_mul] at m
  obtain ⟨l,h⟩ := radial_bound ht hi lu hu
  have hr : ‖(radial u t:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]; exact h
  have i : Integrable (fun x : Phase => series (radial u t:ℂ) x.val) angles :=
    int _ ((series_cont hr).comp continuous_subtype_val)
  rw [m,integral_sub (integrable_const _) i,normalized hr]
  simp

theorem kept_mass (ht : 0 ≤ t) (hi : t ≤ 1/4) (lu : -1 ≤ u) (hu : u ≤ 1) :
    (∫ x, kept u t (cos x.val) ∂angles) = 1 := by
  have h : Continuous (fun x : Phase => free u t (cos x.val)) := by
    unfold free
    have d : Continuous (fun x : Phase => distSq t (cos x.val)) := by unfold distSq; fun_prop
    have e : Continuous (fun x : Phase => edge u (cos x.val)) := by unfold edge; fun_prop
    exact ((continuous_const (y := weight u t * (2*t))).div d
      (fun x => (dist_pos ht hi (cos_le_one x.val)).ne')).mul e
  unfold kept
  rw [integral_sub (integrable_const _) (int _ h),free_mass ht hi lu hu]
  simp

#print axioms positive
#print axioms free_test
#print axioms kept_mass
end
end Passive.Sweep
