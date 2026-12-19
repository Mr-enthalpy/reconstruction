import Passive.DiskScale
import Passive.DiskCoordinate

namespace Passive.Long
noncomputable section
open Ellipse Rim Real Set
variable {a b c d : ℝ}

private theorem split_distance {x y z : ℝ} (h : min x y ≤ z ∧ z ≤ max x y) :
    max |x| |y| ≤ |z| + |x-y| := by
  rcases le_total x y with k|k
  · rw [min_eq_left k,max_eq_right k] at h
    rw [abs_of_nonpos (sub_nonpos.mpr k)]
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self z,neg_le_abs z]
  · rw [min_eq_right k,max_eq_left k] at h
    rw [abs_of_nonneg (sub_nonneg.mpr k)]
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self z,neg_le_abs z]

theorem endpoint_bound (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) :
    max |a-c| |b-d| ≤ |log (onset a b) - log (onset c d)| / 2 +
      4/15 * |limitValue a b - limitValue c d| := by
  let I : Rim := ⟨a,b,l,h,by linarith⟩
  let J : Rim := ⟨c,d,p,j,by linarith⟩
  have s : 0 < cayley a := zero_lt_one.trans_le (cayley_one ⟨l,by linarith⟩)
  have t : 0 < cayley b := zero_lt_one.trans_le (cayley_one ⟨l.trans h.le,by linarith⟩)
  have r : 0 < cayley c := zero_lt_one.trans_le (cayley_one ⟨p,by linarith⟩)
  have w : 0 < cayley d := zero_lt_one.trans_le (cayley_one ⟨p.trans j.le,by linarith⟩)
  have m := split_distance (Period.log_agm_interval t s w r)
  rw [← onset_agm l h u,← onset_agm p j q] at m
  have e : (height b-height d)-(height a-height c) = height I.R-height J.R := by
    rw [← I.length_eq,← J.length_eq]
    change _ = (height b-height a)-(height d-height c)
    ring
  unfold height at e
  rw [e] at m
  have g := I.radius_gap J u q
  have i := (height_bounds (x := a) (y := c) ⟨l,h.le.trans u⟩ ⟨p,j.le.trans q⟩).1
  have k := (height_bounds (x := b) (y := d) ⟨l.trans h.le,u⟩ ⟨p.trans j.le,q⟩).1
  unfold height at i k g
  rw [show limitValue a b = I.V from I.elliptic.symm,show limitValue c d = J.V from J.elliptic.symm]
  apply max_le
  · linarith [(le_max_right ..).trans m]
  · linarith [(le_max_left ..).trans m]

theorem identify_interval (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) :
    (limitValue a b = limitValue c d ∧ onset a b = onset c d) ↔ (a = c ∧ b = d) := by
  constructor
  · rintro ⟨v,m⟩
    have z := endpoint_bound l h u p j q
    simpa [v,m,max_le_iff,sub_eq_zero] using z
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

#print axioms endpoint_bound
#print axioms identify_interval
end
end Passive.Long
