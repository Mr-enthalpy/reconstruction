import Passive.Euclid

/-! Summable majorant and telescoping over either orientation of a crop. -/
namespace Passive.Aperture
noncomputable section
open Finset

def weight (k : ℤ) : ℝ := if k = 0 then 1 else 1/(k:ℝ)^2

theorem weight_pos (k : ℤ) : 0 < weight k := by
  unfold weight
  split
  · norm_num
  · have h : (k:ℝ) ≠ 0 := by exact_mod_cast ‹k ≠ 0›
    positivity

def primitive (k : ℤ) : ℝ :=
  if 0 < k then 2 - 1/(k:ℝ) else 1/(1-(k:ℝ)) - 1

theorem limits (k : ℤ) : -1 ≤ primitive k ∧ primitive k ≤ 2 := by
  unfold primitive
  split
  · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h
    have q : 0 < 1/(k:ℝ) := by have : (0:ℝ) < k := by linarith
                               positivity
    constructor <;> linarith
  · have h : (k:ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ 1-k by linarith)
    have q := one_div_pos.mpr (show (0:ℝ) < 1-k by linarith)
    constructor <;> linarith

theorem decay {x : ℝ} (h : 1 ≤ x) : 1/x^2 ≤ 2*(1/x-1/(x+1)) := by
  have p : 0 < x := by linarith
  field_simp
  nlinarith

theorem step (k : ℤ) : weight k ≤ 2*(primitive (k+1)-primitive k) := by
  rcases lt_trichotomy k 0 with neg|rfl|pos
  · have h : (1:ℝ) ≤ -(k:ℝ) := by exact_mod_cast (show 1 ≤ -k by omega)
    simp only [weight,if_neg neg.ne,primitive,if_neg (show ¬ 0 < k+1 by omega),
      if_neg (not_lt.mpr neg.le),Int.cast_add,Int.cast_one]
    rw [show (1:ℝ)-(k+1) = -(k:ℝ) by ring,← neg_sq (k:ℝ)]
    rw [show (1:ℝ)-k = -(k:ℝ)+1 by ring,sub_sub_sub_cancel_right]
    exact decay h
  · norm_num [weight,primitive]
  · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have p : (0:ℝ) < k := by linarith
    simp only [weight,if_neg pos.ne',primitive,if_pos pos,if_pos (show 0 < k+1 by omega),
      Int.cast_add,Int.cast_one]
    field_simp
    nlinarith

theorem along (k : ℤ) (n : ℕ) :
    ∑ i : Fin n, weight (k+i.val) ≤ 2*(primitive (k+n)-primitive k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_succ,
      show ∀ j : ℤ, k+(j+1) = k+1+j from fun j => by ring]
    linarith [step k,ih (k+1)]

theorem back (k : ℤ) (n : ℕ) :
    ∑ i : Fin n, weight (k-i.val) ≤ 2*(primitive (k+1)-primitive (k+1-n)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,sub_zero,Fin.val_succ,Nat.cast_succ,
      show ∀ j : ℤ, k-(j+1) = k-1-j from fun j => by ring]
    rw [show k+1-((n:ℤ)+1) = k-1+1-n by ring]
    have h := ih (k-1)
    rw [sub_add_cancel] at h ⊢
    linarith [step k]

theorem forward_sum (k : ℤ) (n : ℕ) : ∑ i : Fin n, weight (k+i.val) ≤ 6 := by
  linarith [along k n,(limits (k+n)).2,(limits k).1]

theorem reverse_sum (k : ℤ) (n : ℕ) : ∑ i : Fin n, weight (k-i.val) ≤ 6 := by
  linarith [back k n,(limits (k+1)).2,(limits (k+1-n)).1]

#print axioms forward_sum
#print axioms reverse_sum
end
end Passive.Aperture
