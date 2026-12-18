import Passive.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! The centered interference series in (51) and its endpoint sign change. -/
namespace Passive.Coherent
noncomputable section
open Finset Real

def seriesD (z : ℝ) := -1 + (1/z-z)*log (1-z)
def seriesJ (z : ℝ) := 1/z-z+(1/z^2-z^2)*log (1-z)
def response (t : ℝ) := if t = 0 then 0 else 1-(1/t+t)*log (1+t)

theorem kernel_two (n : ℕ) :
    kernel (n+2) = 1/((n:ℝ)+1) - 1/((n:ℝ)+3) := by
  have p : 0 < ((n:ℝ)+2)^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [kernel,show n+2 ≠ 0 by omega,show n+2 ≠ 1 by omega,if_false,Nat.cast_add,Nat.cast_ofNat]
  field_simp; ring

theorem sum_kernel {z : ℝ} (hz : z ≠ 0) (h : |z| < 1) :
    HasSum (fun j => kernel j * z^j) (seriesD z) := by
  have base := hasSum_pow_div_log_of_abs_lt_one h
  have shifted := (hasSum_nat_add_iff' 2).mpr base
  have a := (base.mul_left z).sub (shifted.mul_left (1/z))
  apply (hasSum_nat_add_iff' 2).mp
  have aux : seriesD z - ∑ i ∈ range 2, kernel i*z^i =
      z*(-log (1-z))-(1/z)*(-log (1-z)-∑ i ∈ range 2, z^(i+1)/((i:ℝ)+1)) := by
    simp [seriesD,sum_range_succ,kernel]
    field_simp; ring
  rw [aux]
  apply a.congr_fun
  intro n
  rw [kernel_two]
  push_cast
  rw [pow_succ z (n+2),pow_succ z (n+1)]
  have p : 0 < (n:ℝ)+2+1 := by positivity
  field_simp; ring

theorem sum_j {z : ℝ} (hz : z ≠ 0) (h : |z| < 1) :
    HasSum (fun n : ℕ => (kernel n + kernel (n+2))*z^(n+1)) (seriesJ z-kernel 1) := by
  have a := sum_kernel hz h
  have b := (hasSum_nat_add_iff' 2).mpr a
  have e : seriesJ z-kernel 1 = z*seriesD z +
      (1/z)*(seriesD z-∑ j ∈ range 2, kernel j*z^j) := by
    simp [seriesD,seriesJ,sum_range_succ,kernel]
    field_simp; ring
  rw [e]
  apply ((a.mul_left z).add (b.mul_left (1/z))).congr_fun
  intro n
  rw [pow_succ z (n+1),pow_succ z n]
  field_simp

theorem centered {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/4) :
    -(t/(1-t^2))*seriesJ (-t) = response t := by
  have e : 0 < 1-t^2 := by nlinarith
  rw [response,if_neg hp.ne',seriesJ,sub_neg_eq_add]
  field_simp; ring_nf

theorem upperQuarter : response (1/4) < response (15/64) := by
  have a := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -(1/4)) (by norm_num) 10)
  have b := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -(15/64)) (by norm_num) 10)
  norm_num [sum_range_succ,response] at a b ⊢
  linarith

theorem lowerQuarter : response 0 < response (1/4) := by
  have a := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -(1/4)) (by norm_num) 4)
  norm_num [sum_range_succ,response] at a ⊢
  linarith

#print axioms sum_j
#print axioms centered
#print axioms lowerQuarter
#print axioms upperQuarter
end
end Passive.Coherent
