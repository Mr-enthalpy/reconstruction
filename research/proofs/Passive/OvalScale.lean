import Passive.OvalRadial

namespace Passive.Ellipse
noncomputable section
open Real
variable {e c s t : ℝ}

def level (e : ℝ) (n : ℕ) (s t : ℝ) := cut n (regular e s t 1) s t

theorem radial_level (a : Range e s) (b : Range e t) (p : 1/2 ≤ c) (q : c ≤ 1) (n : ℕ) :
    level e n (c*s) (c*t) ≤ level e n s t + 3*(1-c) ∧
    level e n s t ≤ level e (n+1) (c*s) (c*t) + (c-1)/2 := by
  unfold level
  by_cases h : s = t
  · subst t; rw [cut_same,cut_same,cut_same]; push_cast; constructor <;> linarith
  have l : 0 < c := by linarith
  have k : c*s ≠ c*t := fun z => h (mul_left_cancel₀ l.ne' z)
  have g : -log c ≤ 2*(1-c) := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr l)).trans
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ l]
    linarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr p)]
  obtain ⟨m,u⟩ := abs_le.mp (radial a b l.le q)
  rw [cut_off h,cut_off k,cut_off k,← mul_sub,abs_mul,abs_of_pos l,
    log_mul l.ne' (abs_pos.mpr (sub_ne_zero.mpr h)).ne',min_add,min_add]
  push_cast
  constructor
  · exact min_le_min (by linarith) (by linarith)
  · exact min_le_min (by linarith) (by linarith [log_le_sub_one_of_pos l])

namespace Segment
variable (S T : Segment e)

theorem scale (p : 1/2 ≤ c) (q : c ≤ 1) (a : S.a = c*T.a) (b : S.b = c*T.b) :
    (1-c)/2 ≤ infimum S.oval-infimum T.oval ∧
    infimum S.oval-infimum T.oval ≤ 3*(1-c) := by
  have l : 0 < c := by linarith
  let f : T.X → S.X := fun x => ⟨c*x.val, by
    rw [a]; exact mul_le_mul_of_nonneg_left x.property.1 l.le,by
    rw [b]; exact mul_le_mul_of_nonneg_left x.property.2 l.le⟩
  let g : S.X → T.X := fun x => ⟨x.val/c, (le_div_iff₀ l).mpr
    (by rw [mul_comm,← a]; exact x.property.1), (div_le_iff₀ l).mpr
    (by rw [mul_comm,← b]; exact x.property.2)⟩
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have eq (x : S.X) : c*(g x).val = x.val := mul_div_cancel₀ _ l.ne'
  have u (n : ℕ) (z : T.X × T.X) :
      S.oval n (Prod.map f f z) ≤ T.oval n z + 3*(1-c) :=
    (radial_level (T.range z.1.property) (T.range z.2.property) p q n).1
  have v (n : ℕ) (z : S.X × S.X) :
      T.oval n (Prod.map g g z) ≤ S.oval (n+1) z + (c-1)/2 := by
    have h := (radial_level (T.range (g z.1).property) (T.range (g z.2).property) p q n).2
    rw [eq,eq] at h
    exact h
  obtain ⟨_,j⟩ := T.trial
  have upper := compare_inf cf u j
  refine ⟨?_,by linarith⟩
  obtain ⟨B,r⟩ := S.trial
  rw [le_sub_iff_add_le]
  apply le_csInf (s := {t | feasible S.oval t}) ⟨B,r⟩
  rintro t ⟨μ,i,h⟩
  have d : feasible (X := S.X) (fun n => S.oval (n+1)) t := ⟨μ,i,fun n => h (n+1)⟩
  linarith [lower _ (push cg v d)]

#print axioms scale
end Segment
end
end Passive.Ellipse
