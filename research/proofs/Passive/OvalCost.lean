import Passive.OvalCompare
import Passive.OvalLaw

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set
variable {e s t : ℝ}

/-- Clip the complete log energy, including the smooth term.
Diagonal atoms cost exactly n at level n. -/
def cut (n : ℕ) (r s t : ℝ) :=
  -log (max (exp (-(n:ℝ))) (|s-t| * exp (-r)))

theorem cut_same (n : ℕ) (r s : ℝ) : cut n r s s = n := by
  simp [cut,max_eq_left (exp_pos _).le]

theorem cut_off {s t : ℝ} (h : s ≠ t) (n : ℕ) (r : ℝ) :
    cut n r s t = min (n:ℝ) (r-log |s-t|) := by
  have p := abs_pos.mpr (sub_ne_zero.mpr h)
  have j := mul_pos p (exp_pos (-r))
  unfold cut
  have v : log (max (exp (-(n:ℝ))) (|s-t| * exp (-r))) =
      max (log (exp (-(n:ℝ)))) (log (|s-t| * exp (-r))) := by
    rcases le_total (exp (-(n:ℝ))) (|s-t| * exp (-r)) with l|l
    · rw [max_eq_right l,max_eq_right (log_le_log (exp_pos _) l)]
    rw [max_eq_left l,max_eq_left (log_le_log j l)]
  rw [v,log_mul p.ne' (exp_pos _).ne',log_exp,log_exp]
  rcases le_total (n:ℝ) (r-log |s-t|) with g|g
  · rw [min_eq_left g,max_eq_left (by linarith),neg_neg]
  rw [min_eq_right g,max_eq_right (by linarith)]
  ring

def disk (s t : ℝ) := log (1-s*t)

theorem clipped (a : Range e s) (b : Range e t) (n : ℕ) :
    |cut n (regular e s t 1) s t - cut n (disk (move e s) (move e t)) (move e s) (move e t)| ≤
      3649*e^3 := by
  have l := a.lo
  by_cases h : s = t
  · subst t
    rw [cut_same,cut_same,sub_self,abs_zero]
    positivity
  have p : 0 < slope e s t := by linarith [slope_pos a b]
  have q : 0 < 1-move e s*move e t := by
    linarith [mul_le_mul (move_range a).2 (move_range b).2 (move_range b).1 (by norm_num)]
  have g : move e s ≠ move e t :=
    sub_ne_zero.mp (by rw [diff]; exact mul_ne_zero (sub_ne_zero.mpr h) p.ne')
  rw [cut_off h,cut_off g,disk,diff,abs_mul,abs_of_pos p,
    log_mul (abs_pos.mpr (sub_ne_zero.mpr h)).ne' p.ne']
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  apply max_le (by positivity)
  convert compare a b using 2
  rw [pulled,log_div q.ne' p.ne']
  ring

#print axioms clipped
end
end Passive.Ellipse
