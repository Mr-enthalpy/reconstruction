import Passive.OvalContract

namespace Passive.Ellipse
noncomputable section
open Threshold

theorem Rim.span (I : Rim) : I.b-I.a ≤ I.R := by
  have p := sep I.lo (I.ab.le.trans I.hi) (I.lo.trans I.ab.le) I.hi
  rw [Rim.R,radius,le_div_iff₀ p]
  exact mul_le_of_le_one_right (sub_nonneg.mpr I.ab.le)
    (sub_le_self _ (mul_nonneg I.lo (I.lo.trans I.ab.le)))

namespace Family
variable (F : Family) {e : ℝ}

theorem moved_span (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    (F.b-F.a)/2 ≤ (F.moved h).R := by
  apply le_trans _ (F.moved h).span
  change (F.b-F.a)/2 ≤ move e (flux e F.l F.b)-move e (flux e F.l F.a)
  rw [diff,div_eq_mul_one_div]
  have r := slope_pos (F.segment h).high (F.segment h).low
  have t : F.b-F.a ≤ flux e F.l F.b-flux e F.l F.a := by
    unfold flux
    linarith [mul_nonneg (mul_nonneg F.p h.1) (sub_nonneg.mpr F.ab.le)]
  exact mul_le_mul t r (by norm_num) (le_trans (sub_nonneg.mpr F.ab.le) t)

theorem upper (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    |F.value e-F.value 0| * (F.b-F.a) ≤ 8*|change e F.l F.a F.b| + 3649*e^3 := by
  have b : (F.b-F.a)/2 ≤ F.initial.R :=
    le_trans (by linarith [F.ab] : (F.b-F.a)/2 ≤ F.b-F.a) F.initial.span
  have k := Rim.modulus (F.moved_span h) b
  obtain ⟨D,l,_,m⟩ := F.change_bounds h
  rw [F.zero,m,abs_mul,abs_of_pos (show 0 < D by linarith)]
  have r := mul_le_mul_of_nonneg_left l (abs_nonneg ((F.moved h).R-F.initial.R))
  have p := (abs_sub_le (F.value e) (F.moved h).V F.initial.V).trans
    (add_le_add (F.approximation h) le_rfl)
  linarith [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr F.ab.le),
    mul_le_of_le_one_right (pow_nonneg h.1 3) (show F.b-F.a ≤ 1 by linarith [F.lo,F.hi])]

theorem orders (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    |F.value e-F.value 0| * (F.b-F.a) ≤ 8*e*|F.f| + 18000*e^2 := by
  have m := (abs_sub_le (change e F.l F.a F.b) (e*F.f) 0).trans
    (add_le_add (F.linear_error h) le_rfl)
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg h.1] at m
  linarith [F.upper h,mul_le_mul_of_nonneg_left h.2 (sq_nonneg e),sq_nonneg e]

theorem critical_order (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (c : F.l = critical F.a F.b) (small : 12000*e ≤ F.g) :
    0 < F.g ∧ e^2*F.g/2 ≤ F.value 0-F.value e ∧
      F.value 0-F.value e ≤ (18000/(F.b-F.a))*e^2 := by
  obtain ⟨l,p⟩ := F.at_threshold c
  have m := F.critical_drop h c small
  refine ⟨p,by linarith,?_⟩
  have r := F.orders h
  rw [l,abs_zero,mul_zero,zero_add,abs_sub_comm] at r
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.ab)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr F.ab.le)).trans r

#print axioms orders
#print axioms critical_order
end Family
end
end Passive.Ellipse
