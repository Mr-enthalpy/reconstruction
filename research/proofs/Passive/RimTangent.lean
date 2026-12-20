import Passive.RimApproach

namespace Passive.Sweep
noncomputable section
open Real Filter Topology Set
variable {x t : ℝ}

theorem edge_end (hx : x ≤ 1) : edge 1 x = 1-x := by
  rw [edge,max_eq_left (sub_nonneg.mpr hx),← sq,sqrt_sq (sub_nonneg.mpr hx)]

theorem edge_deriv (hx : x < 1) : HasDerivAt (fun u => edge u x) (1/2) 1 := by
  have p := sub_pos.mpr hx
  have d := (((hasDerivAt_id' (1:ℝ)).sub_const x).const_mul (1-x)).sqrt (by dsimp; positivity)
  rw [mul_one,← sq,sqrt_sq p.le,show (1-x)/(2*(1-x)) = 1/2 by field_simp] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [edge,max_eq_left (sub_nonneg.mpr (show x < y from hy).le)]

theorem kept_deriv (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x < 1) :
    HasDerivAt (fun u => kept u t x) 0 1 := by
  have d := weight_deriv ht hi le_rfl
  have p := dist_pos ht hi hx.le
  have q : 0 < 1-t := by linarith
  convert d.sub (((d.mul_const (2*t)).div_const (distSq t x)).mul (edge_deriv hx)) using 1
  rw [speed,weight,edge_end hx.le,show distSq t 1=(1-t)^2 by unfold distSq; ring,sqrt_sq q.le]
  field_simp
  unfold distSq
  ring

theorem kept_edge (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x ≤ 1) :
    kept 1 t x = (1-t^2)/distSq t x := by
  have p := dist_pos ht hi hx
  have q : 0 < 1-t := by linarith
  rw [kept,free,weight,edge_end hx,show distSq t 1=(1-t)^2 by unfold distSq; ring,sqrt_sq q.le]
  field_simp
  unfold distSq
  ring

private theorem lower {a b d e f g h : ℝ} (pos : 0 ≤ h) (ab : a ≤ b) (ef : f-e ≤ h)
    (hi : a*g/d ≤ 2) (low : 0 ≤ a*g/d) (j : 0 ≤ 1-g/d*f) :
    -(3*h) ≤ b-b*g/d*f-(a-a*g/d*e) := by
  have v := mul_le_mul_of_nonneg_left ef low
  have w := mul_le_mul_of_nonneg_right hi pos
  have y := mul_nonneg (sub_nonneg.mpr ab) j
  simp only [div_eq_mul_inv] at v w y ⊢
  linarith only [v,w,y,pos]

private theorem edge_lower (hx : x ≤ 1) (u : Param) : u.val-x ≤ edge u.val x := by
  apply le_trans (le_max_left (u.val-x) 0)
  rw [edge,le_sqrt (le_max_right _ _) (by have := sub_nonneg.mpr hx; positivity),sq]
  exact mul_le_mul_of_nonneg_right (max_le (sub_le_sub_right u.property.2 _) (sub_nonneg.mpr hx))
    (le_max_right _ _)

theorem edge_coeff_le (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x ≤ 1) (u : Param) :
    weight u.val t * (2*t) / distSq t x ≤ 2 := by
  rw [div_le_iff₀ (dist_pos ht hi hx)]
  unfold distSq
  linarith only [mul_le_mul_of_nonneg_right (range_weight ht hi u).2 ht,
    mul_le_mul_of_nonneg_left hx ht,hi,sq_nonneg t]

private theorem weight_steps (ht : 0 ≤ t) (hi : t ≤ 1/4) (u : Param) :
    weight u.val t ≤ weight 1 t ∧ weight 1 t - weight u.val t ≤ 3*(1-u.val) := by
  have a := u.property.2
  have h : 0 ≤ 1-u.val := sub_nonneg.mpr a
  have z : (1-u.val)*t/2 ≤ weight 1 t - weight u.val t ∧
      weight 1 t - weight u.val t ≤ 3*(1-u.val)*t :=
    slope ht hi (show u ≤ rightEnd from a)
  constructor <;> linarith [mul_nonneg h ht,mul_le_mul_of_nonneg_left hi h]

private theorem kept_lower (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x ≤ 1) (u : Param) :
    -(3*(1-u.val)) ≤ kept 1 t x - kept u.val t x := by
  have j : 0 ≤ 1-2*t / distSq t x * (1-x) := by
    rw [sub_nonneg,div_mul_eq_mul_div,div_le_one (dist_pos ht hi hx)]
    unfold distSq
    linarith only [sq_nonneg (1-t)]
  have w : 0 ≤ weight u.val t := zero_le_one.trans (range_weight ht hi u).1
  have y : 0 ≤ weight u.val t * (2*t) / distSq t x :=
    div_nonneg (mul_nonneg w (by positivity)) (dist_pos ht hi hx).le
  rw [kept,kept,free,free,edge_end hx]
  exact lower (f := 1-x) (e := edge u.val x) (g := 2*t) (d := distSq t x)
    (sub_nonneg.mpr u.property.2) (weight_steps ht hi u).1
    (by linarith only [edge_lower hx u]) (edge_coeff_le ht hi hx u) y j

theorem kept_diff (ht : 0 ≤ t) (hi : t ≤ 1/4) (hx : x ≤ 1) (u : Param) :
    |kept 1 t x - kept u.val t x| ≤ 3*(1-u.val) := by
  have f : free u.val t x ≤ free 1 t x := free_mono (u := u) (v := rightEnd) ht hi hx u.property.2
  refine abs_le.mpr ⟨kept_lower ht hi hx u,?_⟩
  rw [kept,kept]
  linarith only [f,(weight_steps ht hi u).2]

#print axioms kept_deriv
#print axioms kept_diff
end
end Passive.Sweep
