import Passive.OvalTriple

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Triple
variable (F : Family) {e f : ℝ}

theorem interval_pair (he : e ∈ Set.Icc (0:ℝ) (1/64)) (hf : f ∈ Set.Icc (0:ℝ) (1/64))
    (order : e < f) (d : ℕ) {w : ℝ} (p : 0 ≤ w) (q : w ≤ F.b-F.a) (g : 9*w ≤ f-e) :
    ∃ x y : Space (d+3), Valid 0 x ∧ Valid 0 y ∧
      (camera (d+2) e F.l).op (F.a+w) x = (camera (d+2) f F.l).op F.a y := by
  let r := (1+F.l*e)*w/(f-e)-F.l*F.a
  let t := F.a+w
  let u := flux e F.l t
  let v := flux f F.l F.a
  have ep := mul_nonneg F.p he.1
  have lp := mul_nonneg F.p F.lo
  have dp := sub_pos.mpr order
  have a : 0 ≤ (1+F.l*e)*w/(f-e) := by positivity
  have b : (1+F.l*e)*w/(f-e) ≤ 1/8 := by
    rw [div_le_iff₀ dp]
    have j : F.l*e ≤ 1/64 := (mul_le_of_le_one_left he.1 F.q).trans he.2
    nlinarith
  have c := mul_le_of_le_one_left F.lo F.q
  have low : (-1/4:ℝ) ≤ r := by unfold r; linarith [F.ab,F.hi]
  have high : r ≤ 1/8 := by unfold r; linarith
  have z : 0 ≤ r+F.a := by unfold r; linarith
  have a1 : F.a ≤ u := by
    change F.a ≤ (1+F.l*e)*(F.a+w)
    nlinarith [mul_nonneg ep (add_nonneg F.lo p)]
  have a2 : F.a ≤ v := by
    change F.a ≤ (1+F.l*f)*F.a
    nlinarith [mul_nonneg (mul_nonneg F.p hf.1) F.lo]
  have u1 : t ≤ 1/4 := by unfold t; linarith [F.hi]
  have u2 := scaled he.1 he.2 (add_nonneg F.lo p) u1 F.p F.q
  have v2 := scaled hf.1 hf.2 F.lo (F.ab.le.trans F.hi) F.p F.q
  have eq : u-v = (f-e)*r := by
    unfold u v t r flux
    rw [mul_sub (f-e),mul_div_cancel₀ _ dp.ne']
    ring
  exact ⟨_,_,admissible he hf v2.left v2.right low high (by change 0 ≤ r+v; linarith),
    admissible hf he u2.left u2.right low high (by change 0 ≤ r+u; linarith),
    Triple.equal d (by linarith [he.1]) (by linarith [hf.1]) eq⟩

#print axioms interval_pair
end
end Passive.Ellipse.Family
