import Passive.OvalFamily

namespace Passive.Ellipse.Family
noncomputable section
open Threshold
variable (F : Family) {e : ℝ}

def f := firstChange F.l F.a F.b
def g := secondChange F.l F.a F.b

theorem leading : (F.f < 0 ↔ F.l < critical F.a F.b) ∧
    (0 < F.f ↔ critical F.a F.b < F.l) := by
  have h : 0 < (F.b-F.a)*(1+F.a*F.b) := by
    have a := F.lo
    have b := F.lo.trans_lt F.ab
    have d := sub_pos.mpr F.ab
    positivity
  unfold f firstChange
  constructor
  · exact ⟨fun t => sub_neg.mp (neg_of_mul_neg_right t h.le),
      fun t => mul_neg_of_pos_of_neg h (sub_neg.mpr t)⟩
  · exact ⟨fun t => sub_pos.mp (pos_of_mul_pos_right t h.le),
      fun t => mul_pos h (sub_pos.mpr t)⟩

theorem at_threshold (h : F.l = critical F.a F.b) : F.f = 0 ∧ 0 < F.g := by
  refine ⟨by simp [f,firstChange,h],?_⟩
  have c := (Threshold.cancellation F.lo F.ab F.hi).mpr h
  have u : 0 < 1-F.a^2 := by nlinarith [F.lo,F.ab,F.hi]
  have v : 0 < 1-F.b^2 := by nlinarith [F.lo,F.ab,F.hi]
  have t := mul_pos (mul_pos u v) (sub_pos.mpr (second_positive F.lo F.ab F.hi c))
  have id (x : ℝ) (hx : 0 < 1-x^2) : speed F.l x = first F.l x * (1-x^2) :=
    (div_mul_cancel₀ _ hx.ne').symm
  unfold second at t
  rw [c] at t
  unfold g secondChange
  rw [id F.a u,id F.b v,c]
  convert t using 1
  field_simp
  ring

theorem linear_error (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    |change e F.l F.a F.b-e*F.f| ≤ 2209*e^2 := by
  obtain ⟨d,j,k⟩ := change_exp F.lo F.ab F.hi h.1 h.2 F.p F.q
  rw [j,f,show ∀ a b : ℝ, 0+e*a+e^2*b+e^3*d-e*a=e^2*(b+e*d) by intros; ring,
    abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm 2209]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (horner h.1 (by linarith [h.2]) _ _).trans ?_
  linarith [abs_nonneg (firstChange F.l F.a F.b),abs_nonneg (0:ℝ)]

theorem below (h : e ∈ Set.Icc (0:ℝ) (1/64)) (small : 12000*e ≤ -F.f) :
    -e*F.f/2 ≤ F.value e - F.value 0 := by
  have j := (abs_le.mp (F.linear_error h)).2
  have m := mul_le_mul_of_nonneg_left small h.1
  have t := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith [h.2]) (sq_nonneg e)
  have r := F.increases h (by linarith [sq_nonneg e])
  linarith [sq_nonneg e]

theorem above (h : e ∈ Set.Icc (0:ℝ) (1/64)) (small : 12000*e ≤ F.f) :
    F.value e - F.value 0 ≤ -e*F.f/2 := by
  have j := (abs_le.mp (F.linear_error h)).1
  have m := mul_le_mul_of_nonneg_left small h.1
  have t := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith [h.2]) (sq_nonneg e)
  have r := F.decreases h (by linarith [sq_nonneg e])
  linarith [sq_nonneg e]

theorem critical_drop (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (c : F.l = critical F.a F.b) (small : 12000*e ≤ F.g) :
    F.value e - F.value 0 ≤ -(e^2*F.g)/2 := by
  obtain ⟨d,j,k⟩ := change_exp F.lo F.ab F.hi h.1 h.2 F.p F.q
  change change e F.l F.a F.b = 0+e*F.f+e^2*F.g+e^3*d at j
  rw [(F.at_threshold c).1,mul_zero,zero_add,zero_add] at j
  have m := mul_le_mul_of_nonneg_left small (sq_nonneg e)
  have l : -2209 ≤ d := by
    linarith [neg_le_abs d,abs_nonneg (firstChange F.l F.a F.b),
      abs_nonneg (secondChange F.l F.a F.b),abs_nonneg (0:ℝ)]
  have p := pow_nonneg h.1 3
  have t := mul_le_mul_of_nonneg_left l p
  have r := F.decreases h (by linarith)
  linarith

#print axioms leading
#print axioms at_threshold
#print axioms below
#print axioms above
#print axioms critical_drop
end
end Passive.Ellipse.Family
