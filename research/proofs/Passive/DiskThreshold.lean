import Passive.DiskMass

namespace Passive.Ellipse.Rim
noncomputable section
variable (I : Rim)

theorem threshold_bounds (q : I.R ≤ 1/3) :
    cayley I.a < I.threshold ∧ I.threshold ≤ cayley I.b := by
  rw [← I.peak_formula q I.chosen_min]
  refine ⟨?_,(I.peak_range _).2⟩
  have v : 1 ≤ I.folded.peakVal := (I.folded.peak_range _).1
  rw [I.peak_step q,← mul_assoc] at v
  have d : 0 < 1-I.folded.R := by linarith [I.folded.half]
  have j := I.pos
  have e : cayley I.folded.R * (1-I.R) < 1 := by
    rw [cayley,div_mul_eq_mul_div,div_lt_one d]
    nlinarith [I.half_step,mul_pos I.folded.pos j]
  have k : 0 < I.normal.peakVal := zero_lt_one.trans_le (I.normal.peak_range _).1
  have p := v.trans_lt (mul_lt_mul_of_pos_right e k)
  rw [one_mul,I.shift_peak q I.chosen_min] at p
  exact (one_lt_div (zero_lt_one.trans_le (cayley_one ⟨I.lo,I.ab.le.trans I.hi⟩))).mp p

theorem threshold_gt (q : I.R ≤ 1/3) : 1 < I.threshold :=
  (cayley_one ⟨I.lo,I.ab.le.trans I.hi⟩).trans_lt (I.threshold_bounds q).1

#print axioms threshold_bounds
end
end Passive.Ellipse.Rim
