import Passive.OvalRim

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set
variable {x y c : ℝ}

theorem dilation (lo : 0 < c) (hi : c ≤ 1)
    (a : 0 ≤ x) (b : x ≤ 1/2) (p : 0 ≤ y) (q : y ≤ 1/2) (n : ℕ) :
    cut n (disk x y) x y ≤ cut (n+1) (disk (c*x) (c*y)) (c*x) (c*y) + (c-1) := by
  by_cases e : x = y
  · subst y; rw [cut_same,cut_same]; push_cast; linarith
  have h := sep a b p q
  have j : 1-x*y ≤ 1-c*x*(c*y) := by
    have g := mul_le_mul (mul_le_of_le_one_left a hi) (mul_le_of_le_one_left p hi)
      (mul_nonneg lo.le p) a
    linarith
  have t : disk x y ≤ disk (c*x) (c*y) := log_le_log h j
  have v : c*x ≠ c*y := fun z => e (mul_left_cancel₀ lo.ne' z)
  rw [cut_off e,cut_off v,← mul_sub,abs_mul,abs_of_pos lo,
    log_mul lo.ne' (abs_pos.mpr (sub_ne_zero.mpr e)).ne',add_comm (min _ _) (c-1),add_min]
  push_cast
  apply le_min
  · linarith [min_le_left (n:ℝ) (disk x y-log |x-y|)]
  · linarith [min_le_right (n:ℝ) (disk x y-log |x-y|),log_le_sub_one_of_pos lo]

namespace Rim
variable {I J : Rim}

def expand (_h : I.R ≤ J.R) (x : I.normal.X) : J.normal.X :=
  ⟨J.R*x.val/I.R,div_nonneg (mul_nonneg J.pos.le x.property.1) I.pos.le,
    (div_le_iff₀ I.pos).mpr (mul_le_mul_of_nonneg_left x.property.2 J.pos.le)⟩

theorem relative (h : I.R ≤ J.R) : J.R-I.R ≤ (I.V-J.V)*J.R := by
  let c := I.R/J.R
  have lo : 0 < c := div_pos I.pos J.pos
  have hi : c ≤ 1 := (div_le_one J.pos).mpr h
  have eq (x : I.normal.X) : c * (expand h x).val = x.val := by
    change I.R/J.R*(J.R*x.val/I.R) = x.val
    have u := I.pos
    have v := J.pos
    field_simp
  have cf : Continuous (expand h) := by unfold expand; fun_prop
  have j (x : J.normal.X) : x.val ≤ 1/2 := (show x.val ≤ J.R from x.property.2).trans J.half
  have g (n : ℕ) (z : I.normal.X × I.normal.X) :
      J.normal.K n (Prod.map (expand h) (expand h) z) ≤ I.normal.K (n+1) z + (c-1) := by
    have e := dilation lo hi (expand h z.1).property.1 (j _) (expand h z.2).property.1 (j _) n
    rw [eq,eq] at e
    exact e
  have m : J.normal.V ≤ I.normal.V + (c-1) := by
    obtain ⟨B,b⟩ := I.normal.finite
    apply sub_le_iff_le_add.mp
    apply le_csInf (s := {a | feasible I.normal.K a}) ⟨B,b⟩
    rintro t ⟨μ,p,q⟩
    have a : feasible (X := I.normal.X) (fun n => I.normal.K (n+1)) t :=
      ⟨μ,p,fun n => q (n+1)⟩
    exact sub_le_iff_le_add.mpr (lower _ (push cf g a))
  rw [I.invariant,J.invariant] at m
  have f : I.R = c*J.R := (div_mul_cancel₀ _ J.pos.ne').symm
  linarith [mul_le_mul_of_nonneg_right m J.pos.le]

theorem comparison (h : I.R ≤ J.R) : J.V + (J.R-I.R) ≤ I.V := by
  have m := relative h
  have l := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr h).trans m) J.pos
  linarith [mul_le_of_le_one_right l (show J.R ≤ 1 by linarith [J.half])]

#print axioms relative
#print axioms comparison
end Rim
end
end Passive.Ellipse
