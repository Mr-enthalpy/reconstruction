import Passive.MonicGram
namespace Passive.Monic
noncomputable section
open Finset Real Arc
variable {a b z : ℝ} (h : a < b) {d k : ℕ}

def top (h : a < b) (d k : ℕ) := ∑ i ∈ range k, log (row d h 0 i)

theorem logdet (p : 0 < z) (d : ℕ) :
    log (det h z (d+2)) = ∑ i ∈ range (d+2), log (1+z*row d h 0 i) := by
  rw [diagonal,log_prod _ _ (fun i _ => (add_pos zero_lt_one
    (mul_pos p (positive h 0 i.isLt))).ne'),← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [at_index h 0 i.isLt]
  rfl

theorem below (p : 0 < z) (j : k ≤ d+2) :
    top h d k + k*log z ≤ log (det h z (d+2)) := by
  rw [logdet h p,top,(show (k:ℝ)*log z = ∑ _i ∈ range k, log z by simp)]
  rw [← sum_add_distrib]
  refine le_trans (b := ∑ i ∈ range k, log (1+z*row d h 0 i)) ?_ ?_
  · apply sum_le_sum
    intro i _
    have g := row_pos d h 0 i
    rw [← log_mul g.ne' p.ne',mul_comm (row d h 0 i)]
    exact log_le_log (mul_pos p g) (le_add_of_nonneg_left zero_le_one)
  · apply sum_le_sum_of_subset_of_nonneg (range_mono j)
    exact fun i _ _ => log_nonneg (le_add_of_nonneg_right (mul_pos p (row_pos d h 0 i)).le)

theorem above (j : k ≤ d+2) (e : z = (row d h 0 k)⁻¹) :
    log (det h z (d+2)) ≤ top h d k + k*log z + ((d+2:ℕ):ℝ)*log 2 := by
  have m := row_pos d h 0 k
  have p : 0 < z := e.symm ▸ inv_pos.mpr m
  have v : z * row d h 0 k = 1 := by rw [e,inv_mul_cancel₀ m.ne']
  rw [logdet h p,top,show (k:ℝ)*log z = ∑ _i ∈ range k, log z by simp,← sum_add_distrib,
    show ((d+2:ℕ):ℝ)*log 2 = ∑ _i ∈ range (d+2), log 2 by simp]
  rw [← sum_sdiff (range_mono j),← sum_sdiff (f := fun _ => log 2) (range_mono j)]
  rw [add_left_comm _ (∑ _i ∈ range (d+2) \ range k, log 2)]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have w := (mem_sdiff.mp hi).2
    have l : k ≤ i := le_of_not_gt fun f => w (mem_range.mpr f)
    have t := row_pos d h 0 i
    exact log_le_log (by positivity) (by linarith [mul_le_mul_of_nonneg_left (sorted d h 0 l) p.le])
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have t := row_pos d h 0 i
    have u := mul_le_mul_of_nonneg_left (sorted d h 0 (mem_range.mp hi).le) p.le
    rw [← log_mul t.ne' p.ne',← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)

#print axioms below
#print axioms above
end
end Passive.Monic
