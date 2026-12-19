import Passive.DiskFixed

namespace Passive.Long
noncomputable section
open Real Ellipse Rim

theorem cosh_gap (x y : ℝ) : cosh x - cosh y ≤ cosh x * |x-y| := by
  have g (u v : ℝ) : exp u - exp v ≤ exp u * |u-v| := by
    have m := add_one_le_exp (v-u)
    rw [exp_sub,le_div_iff₀ (exp_pos u)] at m
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (exp_pos u).le]
  have h := g (-x) (-y)
  rw [neg_sub_neg,abs_sub_comm] at h
  rw [cosh_eq,cosh_eq]
  linarith [g x y]

theorem amplitude {a b : ℝ} (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) :
    radius a b * cosh (Q a b 1) ≤ 3 := by
  have r := (radius_range l h.le (by linarith)).1
  have x : cayley b ≤ 5/3 := by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-b)]
    linarith
  rw [(short_identity l h u).2]
  linarith [mul_nonneg r (zero_le_one.trans (cayley_one ⟨l.trans h.le,by linarith⟩))]

theorem scaled_cosh {r s x y v : ℝ} (p : 0 < r) (h : r ≤ s)
    (a : r*cosh x ≤ 3) (b : s*cosh y ≤ 3) (m : s-r ≤ v*s) (q : 0 ≤ v) :
    |r*cosh x-s*cosh y| ≤ 3*|x-y| + 3*v := by
  have w := cosh_pos y
  have j := cosh_gap y x
  rw [abs_sub_comm] at j
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right m w.le,
      mul_le_mul_of_nonneg_left b q,mul_le_mul_of_nonneg_left j p.le,
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h w.le).trans b) (abs_nonneg (x-y))]
  · linarith [mul_le_mul_of_nonneg_right h w.le,
      mul_le_mul_of_nonneg_left (cosh_gap x y) p.le,
      mul_le_mul_of_nonneg_right a (abs_nonneg (x-y))]

theorem component_bound {x y r s U V : ℝ} (a : x ∈ Set.Icc (0:ℝ) (1/4))
    (b : y ∈ Set.Icc (0:ℝ) (1/4)) (p : 3/4 ≤ r)
    (g : U = 1+r*cayley x) (h : V = 1+s*cayley y) :
    3/2*|x-y| ≤ |U-V| + 5/3*|s-r| := by
  have d : 0 < 1-x := by linarith [a.2]
  have e : 0 < 1-y := by linarith [b.2]
  have c : cayley y ≤ 5/3 := by rw [cayley,div_le_iff₀ e]; linarith [b.2]
  have cp := cayley_one (x := y) ⟨b.1,by linarith [b.2]⟩
  have j : 2*|x-y| ≤ |cayley x-cayley y| := by
    have f : 2*(x-y) = (cayley x-cayley y)*((1-x)*(1-y)) := by
      rw [cayley,cayley]; field_simp; ring
    have i := congrArg abs f
    rw [abs_mul,abs_mul,abs_of_pos (mul_pos d e),abs_of_pos (by norm_num : (0:ℝ)<2)] at i
    rw [i]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀
      (by linarith [a.1]) e.le (by linarith [b.1]))
  have k : r*(cayley x-cayley y) = U-V+(s-r)*cayley y := by rw [g,h]; ring
  have t := abs_add_le (U-V) ((s-r)*cayley y)
  rw [← k,abs_mul,abs_of_pos (by linarith : 0 < r),abs_mul,abs_of_pos (by linarith : 0 < cayley y)] at t
  linarith [mul_le_mul_of_nonneg_left c (abs_nonneg (s-r)),
    mul_le_mul_of_nonneg_right p (abs_nonneg (cayley x-cayley y))]

#print axioms scaled_cosh
#print axioms component_bound
end
end Passive.Long
