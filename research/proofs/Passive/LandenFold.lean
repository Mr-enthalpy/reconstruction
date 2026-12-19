import Passive.LandenReflect

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set
variable (I : Rim)

theorem pivot_exists : ∃ x : I.normal.X, I.flip x = x := by
  let f (x : ℝ) := radius x I.R - x
  have c : ContinuousOn f (Icc 0 I.R) := by
    unfold f radius
    apply ContinuousOn.sub _ continuousOn_id
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => (sep hx.1 (hx.2.trans I.half) I.pos.le I.half).ne'
  have m : (0:ℝ) ∈ Icc (f I.R) (f 0) := by simp [f,radius,I.pos.le]
  obtain ⟨x,h,r⟩ := intermediate_value_Icc' I.pos.le c m
  exact ⟨⟨x,h⟩,Subtype.ext (sub_eq_zero.mp r)⟩

def center := I.pivot_exists.choose
def s := I.center.val

theorem center_eq : I.R*(1+I.s^2) = 2*I.s := by
  have eq : (I.R-I.s)/(1-I.s*I.R) = I.s :=
    congrArg Subtype.val I.pivot_exists.choose_spec
  have d : 0 < 1-I.s*I.R := sep (box I.center).1 (box I.center).2 I.pos.le I.half
  rw [div_eq_iff d.ne'] at eq
  linarith

theorem spos : 0 < I.s := by
  linarith [I.center_eq,mul_pos I.pos (show 0 < 1+I.s^2 by positivity)]

theorem s_le : I.s ≤ I.R := I.center.property.2
theorem s_half : I.s ≤ 1/2 := I.s_le.trans I.half

def folded : Rim := ⟨0,I.s^2,le_rfl,pow_pos I.spos _,
  by nlinarith [I.spos,I.s_half]⟩

def fold (x : I.normal.X) : I.folded.X :=
  ⟨x.val*(I.flip x).val,mul_nonneg (box x).1 (box (I.flip x)).1,by
    change x.val*((I.R-x.val)/(1-x.val*I.R)) ≤ I.s^2
    rw [← mul_div_assoc,div_le_iff₀ (sep (box x).1 (box x).2 I.pos.le I.half)]
    linarith [sq_nonneg (x.val-I.s),congrArg (fun z : ℝ => x.val*z) I.center_eq]⟩

theorem fold_cont : Continuous I.fold :=
  (continuous_subtype_val.mul (continuous_subtype_val.comp I.flip_cont)).subtype_mk _

theorem fold_flip (x : I.normal.X) : I.fold (I.flip x) = I.fold x := by
  apply Subtype.ext
  change (I.flip x).val*(I.flip (I.flip x)).val = x.val*(I.flip x).val
  rw [I.flip_flip,mul_comm]

#print axioms center_eq
#print axioms fold_flip
end
end Passive.Ellipse.Rim
