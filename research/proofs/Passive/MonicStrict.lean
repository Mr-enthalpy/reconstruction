import Passive.MonicEnergy
import Passive.MonicSlope

namespace Passive.Long
noncomputable section
open Monic Real Charge Set
variable {a b r s : ℝ} (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
include l h u

theorem ratio_order (p : 1 ≤ r) (q : r ≤ s) :
    Q a b (1/s) ≤ Q a b (1/r) := by
  have t := zero_lt_one.trans_le p
  have v := t.trans_le q
  exact (monotone l h u) ⟨by positivity,(div_le_one v).mpr (p.trans q)⟩
    ⟨by positivity,(div_le_one t).mpr p⟩ (one_div_le_one_div_of_le t q)

theorem strict_before (p : 1 ≤ r) (q : r < s) (k : r < onset a b) :
    Q a b (1/s) < Q a b (1/r) := by
  refine (ratio_order l h u p q.le).lt_of_ne ?_
  intro e
  obtain ⟨x,f,g⟩ := exists_between q
  have m := p.trans_lt q
  have t := zero_lt_one.trans m
  let C := Q a b (1/s)
  let D := F a b (1/s) - (1/s)^2*C
  have i : limitValue a b < C := ((equation2_plateau l h u p).2 k).trans_eq e.symm
  have j : D < 0 := negative_offset l h u (by positivity) ((div_lt_one t).mpr m) rfl i
  have a₁ (y : ℝ) (hy : x ≤ y) (ys : y ≤ s) : J a b y = C + D*y^2 := by
    have n := (p.trans_lt f).trans_le hy
    have a₂ := zero_lt_one.trans n
    have b₁ : Q a b (1/y) = C := le_antisymm
      ((ratio_order l h u p (f.le.trans hy)).trans_eq e.symm)
      (ratio_order l h u n.le ys)
    have b₂ : F a b (1/y)-(1/y)^2*C = D := equal_offset l h u (by positivity)
      (one_div_le_one_div_of_le a₂ ys) ((div_lt_one a₂).mpr n) rfl b₁
    rw [J,sub_eq_iff_eq_add.mp b₂]
    field_simp
    ring
  let w := (s-x)/2
  have v : 0 < w := by unfold w; linarith
  have b₃ : x+w+w=s := by unfold w; ring
  have d := J_midpoint l h u (p.trans f.le) v.le
  rw [b₃,a₁ (x+w) (by linarith) (by linarith),a₁ x le_rfl g.le,a₁ s g.le le_rfl,← b₃] at d
  linarith [mul_neg_of_neg_of_pos j (pow_pos v 2)]

theorem equation2_strict :
    StrictAntiOn (fun r => Q a b (1/r)) (Icc 1 (onset a b)) := by
  intro r hr s hs q
  exact strict_before l h u hr.1 q (q.trans_le hs.2)

theorem same_exponent (p : 1 ≤ r) (q : r < s) :
    Q a b (1/r) = Q a b (1/s) ↔ onset a b ≤ r := by
  constructor
  · intro e; exact le_of_not_gt fun j => (strict_before l h u p q j).ne e.symm
  · intro w
    rw [(equation2_plateau l h u p).1.mpr w,
      (equation2_plateau l h u (p.trans q.le)).1.mpr (w.trans q.le)]

#print axioms equation2_strict
#print axioms same_exponent
end
end Passive.Long
