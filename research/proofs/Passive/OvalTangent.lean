import Passive.OvalRatio

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
variable {e l x y : ℝ}

theorem kernel (p : Small e) (g : Gain l) (a : Site x) (b : Site y) (n : ℕ) :
    cut n (disk (step e l x) (step e l y)) (step e l x) (step e l y) ≤
    cut (n+1) (disk x y) x y + e*score l x y + 52*e^2 := by
  obtain ⟨h,j⟩ := bounds g a b
  have m : -1 ≤ e * score l x y := by
    rw [← (coeff a b l).2]
    have k := (abs_sub _ _).trans (add_le_add j h)
    have f := mul_le_mul p k (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at f
    linarith [(abs_le.mp f).1]
  by_cases t : x = y
  · subst y; rw [cut_same,cut_same]; push_cast; linarith [sq_nonneg e]
  have s := (lt_or_gt_of_ne t).imp (strict p g a b) (strict p g b a)
  have ne : step e l x ≠ step e l y := ne_iff_lt_or_gt.mpr s
  rw [cut_off ne,cut_off t,min_add,min_add]
  push_cast
  apply le_min
  · exact (min_le_left ..).trans (by linarith [sq_nonneg e])
  apply (min_le_right ..).trans
  obtain ⟨u,v⟩ := identities p g a b
  have d := den_pos p g a b
  have w : 0 < 1-x*y := by nlinarith [a.1,a.2,b.1,b.2]
  obtain ⟨r,f,_⟩ := log_factor p g a b h
  obtain ⟨k,_,o⟩ := log_factor p g a b j
  have bp : 0 < factor e l x y (H l x y) := by linarith
  have cp : 0 < factor e l x y (J l x y) := by linarith
  have z := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm t))
  rw [disk,disk,v,abs_sub_comm (step e l x),u,abs_div,abs_mul,abs_of_pos bp,
    abs_of_pos d,abs_sub_comm x,log_div (mul_pos w cp).ne' d.ne',
    log_div (mul_pos z bp).ne' d.ne',log_mul w.ne' cp.ne',log_mul z.ne' bp.ne',
    ← (coeff a b l).2]
  linarith

#print axioms kernel
end
end Passive.Ellipse.Flow
