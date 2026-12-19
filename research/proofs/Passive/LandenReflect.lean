import Passive.OvalConvex

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable (I : Rim)

def flip (x : I.normal.X) : I.normal.X :=
  let r := radius_range (show 0 ≤ x.val from x.property.1) x.property.2 I.half
  ⟨radius x.val I.R,r.1,r.2⟩

theorem flip_spec (x : I.normal.X) :
    cayley (I.flip x).val = cayley I.R / cayley x.val :=
  cayley_radius (box x) ⟨I.pos.le,I.half⟩ x.property.2

theorem cayley_pos {M : Rim} (x : M.X) : 0 < cayley x.val :=
  zero_lt_one.trans_le (cayley_one (box x))

theorem cayley_inj {M : Rim} {x y : M.X} (h : cayley x.val = cayley y.val) : x = y :=
  Subtype.ext (le_antisymm ((cayley_le (box x) (box y)).mp h.le)
    ((cayley_le (box y) (box x)).mp h.ge))

theorem flip_flip (x : I.normal.X) : I.flip (I.flip x) = x := by
  apply cayley_inj
  rw [I.flip_spec,I.flip_spec,div_div_cancel₀]
  exact (zero_lt_one.trans_le (cayley_one ⟨I.pos.le,I.half⟩)).ne'

theorem flip_anti : Antitone I.flip := by
  intro x y h
  apply (cayley_le (box (I.flip y)) (box (I.flip x))).mp
  rw [I.flip_spec,I.flip_spec]
  exact div_le_div_of_nonneg_left (zero_le_one.trans (cayley_one ⟨I.pos.le,I.half⟩))
    (cayley_pos x) ((cayley_le (box x) (box y)).mpr h)

theorem flip_cont : Continuous I.flip := by
  unfold flip radius
  apply Continuous.subtype_mk
  exact Continuous.div (by fun_prop) (by fun_prop)
    fun x => (sep (box x).1 (box x).2 I.pos.le I.half).ne'

theorem flip_K (n : ℕ) (x y : I.normal.X) :
    I.normal.K n (I.flip x,I.flip y) = I.normal.K n (x,y) := by
  have f (u v : I.normal.X) (h : u ≤ v) :
      I.normal.K n (I.flip v,I.flip u) = I.normal.K n (u,v) := by
    rw [as_radius (I.flip_anti h),as_radius h]
    have b (j k : I.normal.X) (l : j ≤ k) : Box (radius j.val k.val) :=
      let d := radius_range (box j).1 (show j.val ≤ k.val from l) (box k).2
      ⟨d.1,d.2.trans (box k).2⟩
    have r := b _ _ (I.flip_anti h)
    have s := b _ _ h
    have m : cayley (radius (I.flip v).val (I.flip u).val) =
        cayley (radius u.val v.val) := by
      rw [cayley_radius (box _) (box _) (I.flip_anti h),cayley_radius (box _) (box _) h,
        I.flip_spec,I.flip_spec]
      have p := cayley_pos u
      have q := cayley_pos v
      have l : 0 < cayley I.R := zero_lt_one.trans_le (cayley_one ⟨I.pos.le,I.half⟩)
      field_simp
    rw [le_antisymm ((cayley_le r s).mp m.le) ((cayley_le s r).mp m.ge)]
  rcases le_total x y with h|h
  · rw [swap_K]; exact f x y h
  rw [f y x h,swap_K]

#print axioms flip_K
end
end Passive.Ellipse.Rim
