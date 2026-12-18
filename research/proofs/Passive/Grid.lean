import Passive.ArcCharges

namespace Passive.Charge
noncomputable section
open Finset Real
variable {n : ℕ} {c : ℝ}

private theorem step (d : ℕ) :
    (d:ℝ) * log (d+1:ℝ) ≤ (d:ℝ) * log d + 1 := by
  rcases eq_or_ne d 0 with h|h
  · simp [h]
  have p : 0 < (d:ℝ) := by positivity
  have z := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < ((d:ℝ)+1)/d by positivity)) p.le
  rw [log_div (by positivity) p.ne',mul_sub,mul_sub, mul_div_cancel₀ _ p.ne'] at z
  linarith

def toll (n : ℕ) (c : ℝ) (d : ℕ) := -log (c * ((d:ℝ)+1) / n)

theorem all_steps (hn : 0 < n) (hc : 0 < c) :
    ∑ d ∈ range n, toll n c d ≤ (n:ℝ)*(1-log c) := by
  let f := fun d : ℕ => (d:ℝ)*(1 + log n - log c - log d)
  calc
    _ ≤ ∑ d ∈ range n, (f (d+1) - f d) := by
      apply sum_le_sum
      intro d _
      unfold toll f
      rw [log_div (by positivity) (by positivity),log_mul hc.ne' (by positivity)]
      push_cast
      linarith [step d]
    _ = _ := by
      rw [sum_range_sub]
      unfold f
      rw [Nat.cast_zero,zero_mul]
      ring

theorem row_bound (hn : 0 < n) (hc : 0 < c) (h1 : c ≤ 1) (z : Fin n → ℂ)
    (sep : ∀ i j : Fin n, i < j → c*((j.val:ℝ)-i.val)/n ≤ ‖z j-z i‖)
    (m : ℕ) (i : Fin n) :
    ∑ j ∈ Ioi i, cap m (z j) (z i) ≤ (n:ℝ)*(1-log c) := by
  let r := fun j : Fin n => j.val - i.val - 1
  have sub : (Ioi i).image r ⊆ range n := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    rw [mem_range]
    unfold r
    omega
  have inj : Set.InjOn r ↑(Ioi i) := by
    intro j hj k hk e
    have a := mem_Ioi.mp hj
    have b := mem_Ioi.mp hk
    unfold r at e
    omega
  calc
    _ ≤ ∑ j ∈ Ioi i, toll n c (r j) := by
      apply sum_le_sum
      intro j hj
      have h := mem_Ioi.mp hj
      have q : ((r j:ℕ):ℝ)+1 = (j.val:ℝ)-i.val := by
        have w : r j + 1 + i.val = j.val := by unfold r; omega
        have e := congrArg Nat.cast (α := ℕ) (β := ℝ) w
        push_cast at e
        linarith
      unfold cap toll
      apply neg_le_neg
      refine log_le_log (by positivity) ?_
      rw [q]
      exact (sep i j h).trans (le_max_right ..)
    _ = _ := (sum_image inj).symm
    _ ≤ ∑ d ∈ range n, toll n c d := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro d hd _
      have h : (d:ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hd)
      exact neg_nonneg.mpr (log_nonpos (by positivity)
        ((div_le_one (by positivity : 0 < (n:ℝ))).mpr
          ((mul_le_of_le_one_left (by positivity) h1).trans h)))
    _ ≤ _ := all_steps hn hc

theorem grid_cost (hn : 0 < n) (hc : 0 < c) (h1 : c ≤ 1) (z : Fin n → ℂ)
    (sep : ∀ i j : Fin n, i < j → c*((j.val:ℝ)-i.val)/n ≤ ‖z j-z i‖)
    (m : ℕ) (hm : m ≤ n) :
    (∑ i, ∑ j, cap m (z i) (z j)) ≤ (n:ℝ)^2 * (2*(1-log c)+1) := by
  have b := sum_le_sum (s := univ) (fun i _ => row_bound hn hc h1 z sep m i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  rw [full_score]
  unfold score
  simp only [← mul_sum]
  have t : (m:ℝ) ≤ n := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n)]

#print axioms grid_cost
end
end Passive.Charge
