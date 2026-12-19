import Passive.SweepMass

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory

theorem denom {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1/4) (u : Param) :
    1-t ≤ √(distSq t u) ∧ √(distSq t u) ≤ 1+t := by
  rw [le_sqrt (by linarith) (dist_pos ht hi u.property.2).le,sqrt_le_iff]
  unfold distSq
  have l := u.property.1
  have r := u.property.2
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem range_weight {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1/4) (u : Param) :
    1 ≤ weight u t ∧ weight u t ≤ 5/3 := by
  have d := sqrt_pos.mpr (dist_pos ht hi u.property.2)
  rw [weight,le_div_iff₀ d,div_le_iff₀ d]
  obtain ⟨l,h⟩ := denom ht hi u
  constructor <;> linarith

theorem slope {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1/4) {u v : Param} (h : u ≤ v) :
    (v.val-u.val)*t/2 ≤ weight v t - weight u t ∧
    weight v t - weight u t ≤ 3*(v.val-u.val)*t := by
  let s := √(distSq t u)
  let r := √(distSq t v)
  have a : 3/4 ≤ s := by unfold s; linarith [(denom ht hi u).1]
  have b : 3/4 ≤ r := by unfold r; linarith [(denom ht hi v).1]
  have c : s ≤ 5/4 := by unfold s; linarith [(denom ht hi u).2]
  have d : r ≤ 5/4 := by unfold r; linarith [(denom ht hi v).2]
  have p : 0 < r := by linarith
  have q : 0 < s := by linarith
  have lo : 27/32 ≤ r*s*(r+s) := by
    convert mul_le_mul (mul_le_mul b a (by norm_num) p.le)
      (show 3/2 ≤ r+s by linarith) (by norm_num) (by positivity) using 1
    norm_num
  have up : r*s*(r+s) ≤ 125/32 := by
    convert mul_le_mul (mul_le_mul d c q.le (by norm_num))
      (show r+s ≤ 5/2 by linarith) (by positivity) (by norm_num) using 1
    norm_num
  have e : weight v t - weight u t = (v.val-u.val)*t * (2*(1+t)/(r*s*(r+s))) := by
    have j : s^2 - r^2 = 2*(v.val-u.val)*t := by
      unfold s r
      rw [sq_sqrt (dist_pos ht hi u.property.2).le,sq_sqrt (dist_pos ht hi v.property.2).le]
      unfold distSq
      ring
    change (1+t)/r - (1+t)/s = _
    have w : 0 < r+s := by positivity
    field_simp
    linear_combination j
  have y : 0 < r*s*(r+s) := by positivity
  have z := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from h)) ht
  rw [e,div_eq_mul_one_div,show 3*(v.val-u.val)*t = (v.val-u.val)*t*3 by ring]
  exact ⟨mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by norm_num) y).mpr (by linarith)) z,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ y).mpr (by linarith)) z⟩

theorem free_mono {t x : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x ≤ 1)
    {u v : Param} (h : u ≤ v) : free u t x ≤ free v t x := by
  have w : weight u t ≤ weight v t := by
    have m := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from h)) ht
    linarith [(slope ht hi h).1]
  have z := dist_pos ht hi hx
  have a : 0 ≤ weight v t := by linarith [(range_weight ht hi v).1]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right w (by positivity)) z.le)
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (show u.val ≤ v.val from h) le_rfl) le_rfl) (sub_nonneg.mpr hx))) (sqrt_nonneg _) (by positivity)

#print axioms slope
end
end Passive.Sweep
