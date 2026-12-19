import Passive.OvalRim

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable {x y z : ℝ}

def cayley (x : ℝ) := (1+x)/(1-x)
abbrev Box (x : ℝ) := x ∈ Icc (0:ℝ) (1/2)

theorem cayley_one (h : Box x) : 1 ≤ cayley x := by
  rw [cayley,le_div_iff₀ (by linarith [h.2] : 0 < 1-x)]
  linarith [h.1]

theorem cayley_le (a : Box x) (b : Box y) : cayley x ≤ cayley y ↔ x ≤ y := by
  rw [cayley,cayley,div_le_div_iff₀ (by linarith [a.2] : 0 < 1-x)
    (by linarith [b.2] : 0 < 1-y)]
  constructor <;> intro e <;> linarith

theorem cayley_radius (a : Box x) (b : Box y) (h : x ≤ y) :
    cayley (radius x y) = cayley y / cayley x := by
  have p := sep a.1 a.2 b.1 b.2
  have q : 0 < 1-radius x y := by linarith [(radius_range a.1 h b.2).2,b.2]
  have u : 0 < 1-x := by linarith [a.2]
  have v : 0 < 1-y := by linarith [b.2]
  have w : 0 < 1+x := by linarith [a.1]
  rw [cayley,div_eq_iff q.ne',cayley,cayley,radius]
  have t : 0 < 1-y*x := by rwa [mul_comm y]
  field_simp [p.ne',t.ne']
  ring

/-- The geometric mean of two pseudohyperbolic distances
is bounded by the distance between the corresponding ordered midpoints. -/
theorem radial_mean (a : Box x) (b : Box y) (c : Box z)
    (h : cayley z ^ 2 = cayley x * cayley y) : x*y ≤ z^2 := by
  have u : 0 < 1-x := by linarith [a.2]
  have v : 0 < 1-y := by linarith [b.2]
  have w : 0 < 1-z := by linarith [c.2]
  unfold cayley at h
  field_simp at h
  have e : (x+y)*(1+z^2) = 2*z*(1+x*y) := by linarith
  let r := √(x*y)
  have r0 : 0 ≤ r := sqrt_nonneg _
  have r2 : r^2 = x*y := sq_sqrt (mul_nonneg a.1 b.1)
  have r1 : r ≤ 1/2 := by nlinarith [mul_le_mul a.2 b.2 b.1 (by norm_num)]
  have m : 2*r ≤ x+y := by nlinarith [a.1,b.1,sq_nonneg (x-y)]
  have l : 0 < 1-r*z := sep r0 r1 c.1 c.2
  rw [← r2] at e ⊢
  have k : (r-z)*(1-r*z) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right m (show 0 ≤ 1+z^2 by positivity)]
  exact pow_le_pow_left₀ r0 (sub_nonpos.mp (nonpos_of_mul_nonpos_left k l)) 2

#print axioms radial_mean
end
end Passive.Ellipse.Rim
