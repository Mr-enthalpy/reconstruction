import Passive.LandenFold

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable (I : Rim)

theorem factors (x y : I.normal.X) :
    (I.fold x).val-(I.fold y).val =
      (x.val-y.val)*((I.flip y).val-x.val)/(1-x.val*I.R) ∧
    1-(I.fold x).val*(I.fold y).val =
      (1-x.val*y.val)*(1-x.val*(I.flip y).val)/(1-x.val*I.R) := by
  have p := sep (box x).1 (box x).2 I.pos.le I.half
  have q := sep (box y).1 (box y).2 I.pos.le I.half
  have u : 0 < 1-I.R*x.val := by rwa [mul_comm I.R]
  have v : 0 < 1-I.R*y.val := by rwa [mul_comm I.R]
  simp only [fold,flip,radius]
  constructor <;> field_simp [p.ne',q.ne',u.ne',v.ne'] <;> ring

theorem branch : ∃ f : I.folded.X → I.normal.X, Monotone f ∧
    ∀ z, I.fold (f z) = z := by
  let g (x : ℝ) := x*radius x I.R
  have c : ContinuousOn g (Icc 0 I.s) := by
    unfold g radius
    apply ContinuousOn.mul continuousOn_id
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => (sep hx.1 (hx.2.trans I.s_half) I.pos.le I.half).ne'
  have r : g I.s = I.s^2 := by
    have d : radius I.s I.R = I.s := congrArg Subtype.val I.pivot_exists.choose_spec
    rw [show g I.s = I.s*radius I.s I.R from rfl,d,sq]
  have l (z : I.folded.X) : ∃ x : I.normal.X, x ≤ I.center ∧ I.fold x = z := by
    obtain ⟨x,h,e⟩ := intermediate_value_Icc I.spos.le c
      (show z.val ∈ Icc (g 0) (g I.s) by rw [r,show g 0 = 0 by simp [g]]; exact z.property)
    exact ⟨⟨x,h.1,h.2.trans I.s_le⟩,h.2,Subtype.ext e⟩
  choose f a b using l
  refine ⟨f,?_,b⟩
  intro t u h
  by_contra! j
  have m : I.center ≤ I.flip (f t) := by
    have k := I.flip_anti (a t)
    rwa [show I.flip I.center = I.center from I.pivot_exists.choose_spec] at k
  have d := (I.factors (f u) (f t)).1
  rw [b,b] at d
  have k : u.val-t.val < 0 := d.trans_lt (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr (show (f u).val < (f t).val from j))
      (sub_pos.mpr (show (f u).val < (I.flip (f t)).val from j.trans_le ((a t).trans m))))
    (sep (box (f u)).1 (box (f u)).2 I.pos.le I.half))
  exact (sub_neg.mp k).not_ge h

#print axioms factors
#print axioms branch
end
end Passive.Ellipse.Rim
