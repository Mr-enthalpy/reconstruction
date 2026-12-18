import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Passive.Threshold
noncomputable section
variable {a b l : ℝ}

def critical (a b : ℝ) := (a^2+a*b+b^2-a^2*b^2)/(1+a*b)
def first (l t : ℝ) := (l*t-t^3)/(1-t^2)
def W (l t : ℝ) := 2*t+t^5-3*l*t^3
def second (l t : ℝ) := W l t/(1-t^2)+t*first l t^2

theorem range (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1/4) :
    0 < critical a b ∧ critical a b < 1 := by
  have b0 := ha.trans_lt h
  have u : 0 < 1-a^2 := by nlinarith
  have v : 0 < 1-b^2 := by nlinarith
  have p : 0 < 1+a*b := by positivity
  unfold critical
  constructor
  · apply div_pos _ p
    nlinarith [mul_nonneg ha b0.le,mul_nonneg (sq_nonneg a) v.le]
  · rw [div_lt_iff₀ p]
    linarith [mul_pos u v]

theorem factor (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1/4) (l : ℝ) :
    first l b - first l a =
      (b-a)*(1+a*b)/((1-a^2)*(1-b^2))*(l-critical a b) := by
  have b0 := ha.trans_lt h
  have u : 0 < 1-a^2 := by nlinarith
  have v : 0 < 1-b^2 := by nlinarith
  have p : 0 < 1+a*b := by positivity
  unfold first critical
  field_simp
  ring

theorem cancellation (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1/4) :
    first l b = first l a ↔ l = critical a b := by
  have u : 0 < 1-a^2 := by nlinarith
  have v : 0 < 1-b^2 := by nlinarith
  have b0 := ha.trans_lt h
  have ba := sub_pos.mpr h
  have e : 0 < (b-a)*(1+a*b)/((1-a^2)*(1-b^2)) := by positivity
  rw [← sub_eq_zero,factor ha h hb,mul_eq_zero]
  simp [e.ne',sub_eq_zero]

theorem second_positive (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1/4)
    (cancel : first l b = first l a) : second l a < second l b := by
  have c := (cancellation ha h hb).mp cancel
  have hl : l < 1 := c.trans_lt (range ha h hb).2
  have b0 := ha.trans_lt h
  have u : 0 < 1-a^2 := by nlinarith
  have v : 0 < 1-b^2 := by nlinarith
  have aw : 0 ≤ W l a := by
    have e : 0 < 2-3*l*a^2 := by nlinarith [mul_le_mul_of_nonneg_right hl.le (sq_nonneg a)]
    unfold W; linarith [mul_nonneg ha e.le,pow_nonneg ha 5]
  have g : 0 < 2-3*l*(a^2+a*b+b^2) := by
    have p : 0 ≤ a^2+a*b+b^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hl.le p]
  have bw : W l a < W l b := by
    unfold W
    linarith [mul_pos (sub_pos.mpr h) g,pow_le_pow_left₀ ha h.le 5]
  unfold second
  rw [cancel]
  apply add_lt_add_of_lt_of_le _ (mul_le_mul_of_nonneg_right h.le (sq_nonneg _))
  rw [div_lt_div_iff₀ u v]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith : 1-b^2 ≤ 1-a^2) aw)
    (mul_lt_mul_of_pos_right bw u)

theorem quarter : critical 0 (1/4) = 1/16 := by norm_num [critical]

#print axioms factor
#print axioms cancellation
#print axioms second_positive
#print axioms quarter
end
end Passive.Threshold
