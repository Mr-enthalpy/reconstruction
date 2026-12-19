import Passive.DiskEquation2

namespace Passive.Monic
noncomputable section
open Charge Long Set
variable {a b x y c : ℝ} (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
include l h u

theorem deviation (c : ℝ) (p : 0 < x) (q : x < y) (w : y < 1) :
    ∃ z ∈ Ioo x y, 2*z*(Q a b z-c) =
      ((F a b y - y^2*c)-(F a b x - x^2*c))/(y-x) := by
  let I : Ellipse.Segment 0 := ⟨a,b,h,⟨le_rfl,by norm_num,l,by linarith⟩,
    ⟨le_rfl,by norm_num,l.trans h.le,by linarith⟩⟩
  let H := fun t => F a b t - t^2*c
  let D := fun t => 2*t*(Q a b t-c)
  have j (t) (e : t ∈ Icc x y) : HasDerivAt H (D t) t := by
    have m : HasDerivAt (fun s : ℝ => s^2*c) (2*t*c) t := by
      simpa using ((hasDerivAt_id' t).pow 2).mul_const c
    unfold D; rw [mul_sub]
    exact (I.disk_deriv u (p.trans_le e.1) (e.2.trans_lt w)).sub m
  exact exists_hasDerivAt_eq_slope H D q
    (fun t e => (j t e).continuousAt.continuousWithinAt)
    (fun t e => j t (Ioo_subset_Icc_self e))

theorem equal_offset (p : 0 < x) (q : x ≤ y) (w : y < 1)
    (i : Q a b x = c) (j : Q a b y = c) :
    F a b y - y^2*c = F a b x - x^2*c := by
  rcases q.eq_or_lt with rfl|g
  · rfl
  obtain ⟨z,⟨m,n⟩,e⟩ := deviation l h u c p g w
  have f := ordered l h u p m (n.le.trans w.le)
  have k := ordered l h u (p.trans m) n w.le
  have t : Q a b z = c := by linarith
  rw [t,sub_self,mul_zero,eq_div_iff (sub_pos.mpr g).ne',zero_mul] at e
  linarith

theorem negative_offset (p : 0 < y) (w : y < 1) (i : Q a b y = c)
    (j : limitValue a b < c) : F a b y-y^2*c < 0 := by
  let I : Ellipse.Segment 0 := ⟨a,b,h,⟨le_rfl,by norm_num,l,by linarith⟩,
    ⟨le_rfl,by norm_num,l.trans h.le,by linarith⟩⟩
  let t := 1/onset a b
  obtain ⟨v,_,s,_⟩ := exact_plateau l h u p.le w.le
  have m := zero_lt_one.trans v
  have d : 0 < t := by unfold t; positivity
  have g : t < y := (div_lt_iff₀ m).mpr (lt_of_not_ge fun e => j.ne (i.symm.trans (s.mpr e)).symm)
  have f : F a b t = t^2*limitValue a b := by
    have k : t*I.rim.threshold ≤ 1 := (div_mul_cancel₀ 1 m.ne').le
    exact (I.mass_attain d.le (g.trans w) k).trans (congrArg (fun y => t^2*y) I.rim.elliptic)
  obtain ⟨z,⟨r,bz⟩,e⟩ := deviation l h u c d g w
  have a₁ := ordered l h u (d.trans r) bz w.le
  have a₂ := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*z)
    (sub_nonpos.mpr (a₁.trans_eq i))
  rw [e,div_nonpos_iff] at a₂
  rcases a₂ with a₂|a₂ <;> linarith [mul_lt_mul_of_pos_left j (pow_pos d 2)]

#print axioms equal_offset
#print axioms negative_offset
end
end Passive.Monic
