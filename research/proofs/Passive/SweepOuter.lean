import Passive.SweepGap
import Passive.SweepReal

namespace Passive.Sweep
noncomputable section
open Real Arc
variable {t u x : ℝ}

def depth (u x : ℝ) := √((x-u)/(x+1))
def shrink (h : ℝ) := (1-h)/(1+h)

theorem depth_range (l : -1 < u) (g : u < x) :
    0 < depth u x ∧ depth u x < 1 ∧ (x+1)*depth u x^2 = x-u := by
  have a : 0 < x+1 := by linarith
  have b := div_pos (sub_pos.mpr g) a
  exact ⟨sqrt_pos.mpr b, by unfold depth; rw [sqrt_lt' (by norm_num : (0:ℝ) < 1), one_pow,div_lt_one a]; linarith,
    by rw [depth,sq_sqrt b.le,mul_div_cancel₀ _ a.ne']⟩

theorem shrink_range {h : ℝ} (p : 0 < h) (l : h < 1) :
    0 < shrink h ∧ shrink h < 1 := by
  unfold shrink
  exact ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem weight_sq (ht : 0 ≤ t) (hi : t ≤ 1/4) (hu : u ≤ 1) :
    distSq t u * weight u t ^ 2 = (1+t)^2 := by
  have e := dist_pos ht hi hu
  rw [weight,div_pow,sq_sqrt e.le,mul_div_cancel₀ _ e.ne']

theorem depth_dist (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (g : u < x) (hx : x ≤ 1) :
    distSq t x * (1-depth u x^2) = distSq t u * (1-(weight u t * depth u x)^2) := by
  have e := weight_sq ht hi (g.le.trans hx)
  have p := (depth_range l g).2.2
  rw [mul_pow,mul_sub (distSq t u),← mul_assoc (distSq t u) (weight u t ^ 2),e]
  unfold distSq
  linear_combination 2*t*p

theorem depth_limit (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (g : u < x) (hx : x ≤ 1) :
    weight u t * depth u x < 1 := by
  obtain ⟨a,b,_⟩ := depth_range l g
  have p : 0 < 1-depth u x^2 := by nlinarith
  have e := mul_pos (dist_pos ht hi hx) p
  rw [depth_dist ht hi l g hx] at e
  have z := pos_of_mul_pos_right e (dist_pos ht hi (g.le.trans hx)).le
  nlinarith

theorem outer_scale (l : -1 < u) (g : u < x) (y : ℝ) :
    x-point (-1) u y = (u+1)/4/shrink (depth u x) *
      distSq (shrink (depth u x)) (cos y) := by
  obtain ⟨a,b,p⟩ := depth_range l g
  have m : 0 < 1-depth u x := by linarith
  have n : 0 < 1+depth u x := by linarith
  unfold point distSq shrink
  field_simp
  linear_combination -8*p

theorem radial_fraction (ht : 0 ≤ t) (hi : t ≤ 1/4) (hu : u ≤ 1) {h : ℝ} (hp : 0 ≤ h) :
    1-radial u t * shrink h = (1-radial u t)*(1+weight u t*h)/(1+h) := by
  have s := sqrt_pos.mpr (dist_pos ht hi hu)
  unfold radial weight shrink
  field_simp
  ring

#print axioms depth_limit
#print axioms outer_scale
end
end Passive.Sweep
