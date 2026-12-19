import Passive.OvalRelative

namespace Passive.Ellipse
noncomputable section
open Set

theorem Rim.short (I : Rim) : I.R ≤ 4/3*(I.b-I.a) := by
  have g := sep I.lo (I.ab.le.trans I.hi) (I.lo.trans I.ab.le) I.hi
  have m : 3/4 ≤ 1-I.a*I.b := by
    linarith [mul_le_mul (I.ab.le.trans I.hi) I.hi (I.lo.trans I.ab.le) (by norm_num)]
  rw [Rim.R,radius,div_le_iff₀ g]
  linarith [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr I.ab.le)]

namespace Family
variable (F : Family) {e : ℝ}

theorem moved_short (h : e ∈ Icc (0:ℝ) (1/64)) :
    (F.moved h).R ≤ 2*(F.b-F.a) := by
  have s := (F.segment h).high
  have t := (F.segment h).low
  have m : slope e (F.segment h).b (F.segment h).a ≤ 9/8 := by
    have l := s.left
    have u := t.left
    have a := h.1
    have b : e^2 ≤ 1/4096 := by nlinarith [h.2]
    unfold slope
    linarith [mul_nonneg a (by unfold cubic; positivity :
      0 ≤ cubic (F.segment h).b (F.segment h).a),
      mul_le_mul_of_nonneg_left (fifth_le s t) (sq_nonneg e)]
  apply (F.moved h).short.trans
  change 4/3*(move e (F.segment h).b-move e (F.segment h).a) ≤ _
  rw [diff]
  have j : (F.segment h).b-(F.segment h).a ≤ 9/8*(F.b-F.a) := by
    have g : 1+F.l*e ≤ 9/8 := by linarith [mul_le_of_le_one_left h.1 F.q,h.2]
    change (1+F.l*e)*F.b-(1+F.l*e)*F.a ≤ _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right g (sub_nonneg.mpr F.ab.le)
  linarith [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr (F.segment h).ab.le),F.ab]

theorem drop (h : e ∈ Icc (0:ℝ) (1/64)) (c : 0 ≤ F.rel e) :
    F.value e-F.value 0 ≤ 3649*e^3-F.rel e/2 := by
  obtain ⟨D,p,q,r⟩ := F.change_eq h
  rw [F.rel_eq] at r
  have w := sub_pos.mpr F.ab
  have j := nonneg_of_mul_nonneg_left (r ▸ mul_nonneg w.le c :
    0 ≤ ((F.moved h).R-F.initial.R)*D) p
  have m := Rim.relative (sub_nonneg.mp j)
  have k := nonneg_of_mul_nonneg_left (j.trans m) (F.moved h).pos
  have t := mul_le_mul_of_nonneg_left (F.moved_short h) k
  have d : F.rel e/2 ≤ F.initial.V-(F.moved h).V := by
    apply le_of_mul_le_mul_left _ w
    linarith [mul_le_of_le_one_right j q]
  rw [F.zero]
  linarith [(abs_le.mp (F.approximation h)).2]

theorem rise (h : e ∈ Icc (0:ℝ) (1/64)) (c : F.rel e ≤ 0) :
    -F.rel e/2-3649*e^3 ≤ F.value e-F.value 0 := by
  obtain ⟨D,p,q,r⟩ := F.change_eq h
  rw [F.rel_eq] at r
  have w := sub_pos.mpr F.ab
  have j := nonpos_of_mul_nonpos_left (r ▸ mul_nonpos_of_nonneg_of_nonpos w.le c :
    ((F.moved h).R-F.initial.R)*D ≤ 0) p
  have m := Rim.relative (sub_nonpos.mp j)
  have k := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (sub_nonpos.mp j)).trans m) F.initial.pos
  have l : F.initial.R ≤ 2*(F.b-F.a) :=
    F.initial.short.trans (by change 4/3*(F.b-F.a) ≤ _; linarith)
  have t := mul_le_mul_of_nonneg_left l k
  have d : -F.rel e/2 ≤ (F.moved h).V-F.initial.V := by
    apply le_of_mul_le_mul_left _ w
    linarith [mul_le_mul_of_nonpos_left q j]
  rw [F.zero]
  linarith [(abs_le.mp (F.approximation h)).1]

#print axioms moved_short
#print axioms drop
#print axioms rise
end Family
end
end Passive.Ellipse
