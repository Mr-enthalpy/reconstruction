import Passive.OvalSpan

namespace Passive.Ellipse.Family
noncomputable section
open Set
variable (F : Family) {e x : ℝ}

theorem sign_test (h : e ∈ Icc (0:ℝ) (1/64)) (p : 0 < e) :
    (9605*e^2 < F.alpha+e*F.beta → F.value e < F.value 0) ∧
    (F.alpha+e*F.beta < -9605*e^2 → F.value 0 < F.value e) := by
  obtain ⟨d,j,k⟩ := F.rel_exp h
  have g := pow_pos p 3
  have m : |d| ≤ 2307 := by linarith [abs_nonneg F.alpha,abs_nonneg F.beta,abs_nonneg (0:ℝ)]
  obtain ⟨a,b⟩ := abs_le.mp m
  constructor
  · intro q
    have t := mul_lt_mul_of_pos_left q p
    have v := mul_le_mul_of_nonneg_left a g.le
    linarith [F.drop h (by linarith)]
  · intro q
    have t := mul_lt_mul_of_pos_left q p
    have v := mul_le_mul_of_nonneg_left b g.le
    linarith [F.rise h (by linarith)]

theorem unit_drop (p : 0 < e) (q : e ≤ 1/8192) : F.curve e 1 < 0 := by
  have h : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,by linarith⟩
  have a : 3/4 ≤ (F.tune 1).alpha := by
    rw [alpha,F.tuned (right_mem_Icc.mpr zero_le_one)]
    change 3/4 ≤ 1*(1+F.a*F.b)-(F.a^2+F.a*F.b+F.b^2-F.a^2*F.b^2)
    nlinarith [F.lo,F.ab,F.hi,mul_nonneg (sq_nonneg F.a) (sq_nonneg F.b)]
  obtain ⟨d,_,k⟩ := (F.tune 1).rel_exp h
  have b : -2307 ≤ (F.tune 1).beta := by
    linarith [abs_nonneg (0:ℝ),abs_nonneg (F.tune 1).alpha,abs_nonneg d,
      neg_le_abs (F.tune 1).beta]
  have t := ((F.tune 1).sign_test h p).1 (by
    linarith [mul_le_mul_of_nonneg_left b p.le,mul_le_mul_of_nonneg_left q p.le])
  rw [curve,sub_neg,show F.value 0 = (F.tune 1).value 0 by rw [zero,zero]; rfl]
  exact t

theorem crossing (p : 0 < e) (q : e ≤ 1/8192) :
    (∃! x, F.Root e x) ↔ 0 ≤ F.curve e 0 := by
  have h : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,by linarith⟩
  have j := F.anti h p
  constructor
  · rintro ⟨x,r,_⟩
    exact r.2.symm.trans_le (j.antitoneOn ⟨le_rfl,zero_le_one⟩ r.1 r.1.1)
  · intro l
    obtain ⟨x,hx,z⟩ := intermediate_value_Icc' zero_le_one (F.curve_continuous h)
      (show (0:ℝ) ∈ Icc (F.curve e 1) (F.curve e 0) from ⟨(F.unit_drop p q).le,l⟩)
    exact ⟨x,⟨hx,z⟩,fun y r => j.injOn r.1 hx (r.2.trans z.symm)⟩

def test (e : ℝ) := (F.tune 0).alpha + e*(F.tune 0).beta

theorem transition (p : 0 < e) (q : e ≤ 1/8192) :
    (9605*e^2 < F.test e → ∀ x ∈ Icc (0:ℝ) 1, F.curve e x < 0) ∧
    (F.test e < -9605*e^2 → ∃! x, F.Root e x) := by
  have h : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,by linarith⟩
  have j := (F.tune 0).sign_test h p
  rw [show (F.tune 0).value 0 = F.value 0 by rw [zero,zero]; rfl] at j
  constructor
  · intro t y hy
    exact lt_of_le_of_lt ((F.anti h p).antitoneOn ⟨le_rfl,zero_le_one⟩ hy hy.1) (sub_neg.mpr (j.1 t))
  · intro t
    exact (F.crossing p q).mpr (sub_nonneg.mpr (j.2 t).le)

theorem shrinking (p : 0 < e) (q : e ≤ 1/8192) (z : F.a = 0) (u : F.b^2 ≤ e)
    (hx : x ∈ Icc (0:ℝ) 1) : F.curve e x ≤ 3649*e^3-e^2/2 ∧ F.curve e x < 0 := by
  have h : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,by linarith⟩
  have a : e^2 ≤ (F.tune 0).rel e := by
    rw [rel,F.tuned (left_mem_Icc.mpr zero_le_one)]
    change e^2 ≤ stretch e 0 F.a F.b*(1-F.a*F.b)-(1-image e 0 F.a*image e 0 F.b)
    rw [z,show image e 0 0 = 0 by simp [image,move,flux]]
    simp only [stretch,cubic,fifth,zero_mul,one_mul,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),one_pow,sub_zero,mul_one]
    linarith [mul_le_mul_of_nonneg_left u p.le,mul_nonneg (sq_nonneg e) (pow_nonneg
      (F.lo.trans F.ab.le) 4)]
  have j := (F.tune 0).drop h ((sq_nonneg e).trans a)
  rw [show (F.tune 0).value 0 = F.value 0 by rw [zero,zero]; rfl] at j
  have r := (F.anti h p).antitoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1
  have k : F.curve e x ≤ 3649*e^3-e^2/2 := r.trans (by unfold curve; linarith)
  exact ⟨k,by linarith [mul_le_mul_of_nonneg_right q (sq_nonneg e),pow_pos p 2]⟩

#print axioms sign_test
#print axioms unit_drop
#print axioms crossing
#print axioms transition
#print axioms shrinking
end
end Passive.Ellipse.Family
