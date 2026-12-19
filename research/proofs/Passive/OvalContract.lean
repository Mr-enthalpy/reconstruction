import Passive.OvalSign

namespace Passive.Ellipse
noncomputable section
open Real
variable {x y c : ℝ}

theorem contraction (lo : 0 < c) (hi : c ≤ 1)
    (a : 0 ≤ x) (b : x ≤ 1/2) (p : 0 ≤ y) (q : y ≤ 1/2) (n : ℕ) :
    cut n (disk (c*x) (c*y)) (c*x) (c*y) ≤ cut n (disk x y) x y + 2*(1-c)/c := by
  have m : 0 ≤ 2*(1-c)/c := div_nonneg (by linarith) lo.le
  by_cases e : x = y
  · subst y; rw [cut_same,cut_same]; linarith
  have h := sep a b p q
  have j := sep (mul_nonneg lo.le a) ((mul_le_of_le_one_left a hi).trans b)
    (mul_nonneg lo.le p) ((mul_le_of_le_one_left p hi).trans q)
  have v : c*x ≠ c*y := fun z => e (mul_left_cancel₀ lo.ne' z)
  rw [cut_off e,cut_off v,← mul_sub,abs_mul,abs_of_pos lo,
    log_mul lo.ne' (abs_pos.mpr (sub_ne_zero.mpr e)).ne',min_add]
  apply le_min
  · exact (min_le_left ..).trans (le_add_of_nonneg_right m)
  apply (min_le_right ..).trans
  have r := log_le_sub_one_of_pos (div_pos j (mul_pos lo h))
  have t : (1-c*x*(c*y))/(c*(1-x*y))-1 ≤ 2*(1-c)/c := by
    rw [sub_le_iff_le_add,div_le_iff₀ (mul_pos lo h),add_mul,← mul_assoc (_ / c) c,
      div_mul_cancel₀ _ lo.ne']
    have l : 0 ≤ 1-2*x*y-c*x*y := by
      linarith [mul_le_of_le_one_left (mul_nonneg a p) hi,mul_le_mul b q p (by norm_num)]
    linarith [mul_nonneg (sub_nonneg.mpr hi) l]
  rw [log_div j.ne' (mul_pos lo h).ne',log_mul lo.ne' h.ne'] at r
  unfold disk
  linarith

namespace Rim
variable {I J : Rim}

theorem reverse_bound (h : I.R ≤ J.R) :
    (I.V-J.V)*I.R ≤ 2*(J.R-I.R) := by
  let c := I.R/J.R
  have lo : 0 < c := div_pos I.pos J.pos
  have hi : c ≤ 1 := (div_le_one J.pos).mpr h
  let f : J.normal.X → I.normal.X := fun z =>
    ⟨c*z.val,mul_nonneg lo.le z.property.1,
      (mul_le_mul_of_nonneg_left (show z.val ≤ J.R from z.property.2) lo.le).trans
      (div_mul_cancel₀ _ J.pos.ne').le⟩
  have cf : Continuous f := by unfold f; fun_prop
  have j (x : J.normal.X) : x.val ≤ 1/2 := (show x.val ≤ J.R from x.property.2).trans J.half
  have g (n : ℕ) (z : J.normal.X × J.normal.X) :
      I.normal.K n (Prod.map f f z) ≤ J.normal.K n z + 2*(1-c)/c :=
    contraction lo hi z.1.property.1 (j _) z.2.property.1 (j _) n
  obtain ⟨B,b⟩ := J.normal.finite
  have k : I.normal.V ≤ J.normal.V + 2*(1-c)/c := compare_inf cf g b
  rw [I.invariant,J.invariant,add_comm,← sub_le_iff_le_add,le_div_iff₀ lo] at k
  have d := mul_le_mul_of_nonneg_right k J.pos.le
  rw [mul_assoc,show c*J.R = I.R from div_mul_cancel₀ _ J.pos.ne',mul_assoc,
    sub_mul 1 c,one_mul,show c*J.R = I.R from div_mul_cancel₀ _ J.pos.ne'] at d
  exact d

theorem modulus {w : ℝ} (a : w ≤ I.R) (b : w ≤ J.R) :
    |I.V-J.V| * w ≤ 2*|I.R-J.R| := by
  rcases le_total I.R J.R with h|h
  · have m := comparison h
    rw [abs_of_nonneg (show 0 ≤ I.V-J.V by linarith),abs_of_nonpos (sub_nonpos.mpr h)]
    exact (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ I.V-J.V)).trans
      (by linarith [reverse_bound h])
  · have m := comparison h
    rw [abs_sub_comm,abs_sub_comm I.R,abs_of_nonneg (show 0 ≤ J.V-I.V by linarith),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact (mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ J.V-I.V)).trans
      (by linarith [reverse_bound h])

#print axioms reverse_bound
#print axioms modulus
end Rim
end
end Passive.Ellipse
