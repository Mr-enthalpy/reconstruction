import Passive.DiskShiftPair

namespace Passive.Long
noncomputable section
open Ellipse.Rim Real

/-- Even a continuum of ratios separated from the edge can miss an interval change. -/
theorem blind_window {r : ℝ} (p : 1 < r) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y ≤ 1/4 ∧ onset 0 x < onset x y ∧
      ∀ t : ℝ, 0 ≤ t → t*r ≤ 1 → Q 0 x t = Q x y t := by
  let z := min (5/4) (√r)
  have g : 1 < z := lt_min (by norm_num) (by
    rw [lt_sqrt (by norm_num)]; linarith)
  have k : z ≤ 5/4 := min_le_left ..
  have m : z*z ≤ r := by
    rw [← sq]
    exact (sq_le_sq₀ (by linarith) (sqrt_nonneg r)).mpr
      (show z ≤ √r from min_le_right ..) |>.trans (sq_sqrt (by linarith)).le
  let x := Warp.decode z
  let y := Warp.decode (z*z)
  obtain ⟨a,b⟩ := Warp.back (x := z) ⟨g.le,by linarith⟩
  obtain ⟨c,d⟩ := Warp.back (x := z*z) ⟨by nlinarith,by nlinarith⟩
  have u : 0 < x := by unfold x Warp.decode; exact div_pos (by linarith) (by linarith)
  have v : x < y := by
    apply lt_of_not_ge
    intro f
    have j := (cayley_le c a).mpr f
    rw [b,d] at j
    nlinarith
  have h : y ≤ 1/4 := by
    rw [← (cayley_le c (by constructor <;> norm_num : Box (1/4))),d]
    norm_num [cayley]; nlinarith
  have e : x ≤ 1/4 := v.le.trans h
  obtain ⟨w,i⟩ := move_interval le_rfl u e u.le v h (zero_lt_one.trans g)
    (by simpa [cayley] using b) (by rw [b,d])
  have o := (exact_plateau le_rfl u e (t := 0) le_rfl zero_le_one).1
  have f : onset 0 x < onset x y := by rw [i]; nlinarith
  have j : onset x y ≤ r := by
    rw [onset_agm u.le v h,b,d]
    exact (Period.agm_box (by linarith) (by nlinarith)).2.trans m
  refine ⟨x,y,u,v,h,f,?_⟩
  intro t l q
  have s : t ≤ 1 := by nlinarith
  have zt := (mul_le_mul_of_nonneg_left j l).trans q
  rw [(exact_plateau le_rfl u e l s).2.2.1.mpr ((mul_le_mul_of_nonneg_left f.le l).trans zt),
    (exact_plateau u.le v h l s).2.2.1.mpr zt,w]

#print axioms blind_window
end
end Passive.Long
