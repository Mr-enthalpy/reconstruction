import Passive.OvalEndpoint
import Passive.OvalDilate

namespace Passive.Ellipse
noncomputable section
open Real Threshold

structure Family where
  a : ℝ
  b : ℝ
  l : ℝ
  lo : 0 ≤ a
  ab : a < b
  hi : b ≤ 1/4
  p : 0 ≤ l
  q : l ≤ 1

namespace Family
variable (F : Family) {e : ℝ}

def initial : Rim := ⟨F.a,F.b,F.lo,F.ab,by linarith [F.hi]⟩

def segment (h : e ∈ Set.Icc (0:ℝ) (1/64)) : Segment e where
  a := flux e F.l F.a
  b := flux e F.l F.b
  ab := mul_lt_mul_of_pos_left F.ab (by nlinarith [mul_nonneg F.p h.1])
  low := scaled h.1 h.2 F.lo (F.ab.le.trans F.hi) F.p F.q
  high := scaled h.1 h.2 (F.lo.trans F.ab.le) F.hi F.p F.q

def moved (h : e ∈ Set.Icc (0:ℝ) (1/64)) : Rim :=
  ⟨image e F.l F.a,image e F.l F.b,(move_range (F.segment h).low).1,
    (F.segment h).order,(move_range (F.segment h).high).2⟩

def value (e : ℝ) :=
  if h : e ∈ Set.Icc (0:ℝ) (1/64) then infimum (F.segment h).oval else 0

theorem approximation (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    |F.value e - (F.moved h).V| ≤ 3649*e^3 := by
  rw [value,dif_pos h]
  exact (F.segment h).energy

theorem zero : F.value 0 = F.initial.V := by
  have h := F.approximation (e := 0) (by constructor <;> norm_num)
  have eq : F.moved (e := 0) (by constructor <;> norm_num) = F.initial := by
    simp [moved,initial,image,move,flux]
  rw [eq] at h
  simpa [sub_eq_zero] using h

theorem change_bounds (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    ∃ D : ℝ, 1/2 ≤ D ∧ D ≤ 1 ∧ change e F.l F.a F.b = ((F.moved h).R - F.initial.R)*D := by
  let I := F.initial
  let J := F.moved h
  have b (A : Rim) : 0 < 1-A.a*A.b ∧ 1-A.a*A.b ≤ 1 :=
    ⟨sep A.lo (A.ab.le.trans A.hi) (A.lo.trans A.ab.le) A.hi,
      sub_le_self _ (mul_nonneg A.lo (A.lo.trans A.ab.le))⟩
  have i := (b I).1
  have j := (b J).1
  have low (A : Rim) : 3/4 ≤ 1-A.a*A.b := by
    linarith [mul_le_mul (A.ab.le.trans A.hi) A.hi (A.lo.trans A.ab.le) (by norm_num)]
  refine ⟨(1-I.a*I.b)*(1-J.a*J.b),by
    linarith [mul_le_mul (low I) (low J) (by norm_num) i.le],
    mul_le_one₀ (b I).2 j.le (b J).2,?_⟩
  change (J.b-J.a)*(1-I.a*I.b)-(I.b-I.a)*(1-J.a*J.b) = (J.R-I.R)*_
  unfold Rim.R radius
  rw [sub_mul (_ / _) (_ / _), mul_comm (1-I.a*I.b),← mul_assoc,div_mul_cancel₀ _ j.ne',
    mul_comm (1-J.a*J.b),← mul_assoc,div_mul_cancel₀ _ i.ne']

theorem change_eq (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ change e F.l F.a F.b = ((F.moved h).R - F.initial.R)*D := by
  obtain ⟨D,p,q⟩ := F.change_bounds h
  exact ⟨D,by linarith,q⟩

theorem decreases (h : e ∈ Set.Icc (0:ℝ) (1/64)) (c : 0 ≤ change e F.l F.a F.b) :
    F.value e - F.value 0 ≤ 3649*e^3 - change e F.l F.a F.b := by
  obtain ⟨D,p,q,r⟩ := F.change_eq h
  rw [r] at c
  have j := nonneg_of_mul_nonneg_left c p
  have m := Rim.comparison (sub_nonneg.mp j)
  rw [F.zero,r]
  linarith [(abs_le.mp (F.approximation h)).2,mul_le_of_le_one_right j q]

theorem increases (h : e ∈ Set.Icc (0:ℝ) (1/64)) (c : change e F.l F.a F.b ≤ 0) :
    -change e F.l F.a F.b - 3649*e^3 ≤ F.value e - F.value 0 := by
  obtain ⟨D,p,q,r⟩ := F.change_eq h
  rw [r] at c
  have j := nonpos_of_mul_nonpos_left c p
  have m := Rim.comparison (sub_nonpos.mp j)
  rw [F.zero,r]
  linarith [(abs_le.mp (F.approximation h)).1,mul_le_mul_of_nonpos_left q j]

#print axioms zero
#print axioms decreases
#print axioms increases
end Family
end
end Passive.Ellipse
