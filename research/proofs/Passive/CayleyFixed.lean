import Passive.CayleyMoment
import Passive.CayleyQuintic

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory Warp
variable (I : Rim) {e : ℝ} (q : I.b ≤ 1/3) (p : Small e)

def shaped (e : ℝ) (x : I.X) := quintic (cayley I.a) (cayley I.b) e (cayley x.val)

include q p in
theorem shaped_bounds (x : I.X) :
    cayley I.a ≤ I.shaped e x ∧ I.shaped e x ≤ cayley I.b :=
  quintic_range (coordinate I.lo (I.ab.le.trans q)) (coordinate (I.lo.trans I.ab.le) q) p
    ((cayley_le ⟨I.lo,I.ab.le.trans I.hi⟩ (box x)).mpr x.property.1)
    ((cayley_le (box x) ⟨I.lo.trans I.ab.le,I.hi⟩).mpr x.property.2)

include q p in
theorem decode_shaped (x : I.X) :
    decode (I.shaped e x) ∈ Icc I.a I.b ∧ cayley (decode (I.shaped e x)) = I.shaped e x := by
  have a : Box I.a := ⟨I.lo,I.ab.le.trans I.hi⟩
  have b : Box I.b := ⟨I.lo.trans I.ab.le,I.hi⟩
  obtain ⟨l,h⟩ := I.shaped_bounds q p x
  obtain ⟨u,v⟩ := back (show I.shaped e x ∈ Icc (1:ℝ) 3 from
    ⟨(cayley_one a).trans l,h.trans ((coordinate b.1 q).2.trans (by norm_num))⟩)
  exact ⟨⟨(cayley_le a u).mp (l.trans_eq v.symm),(cayley_le u b).mp (v.trans_le h)⟩,v⟩

def deform (q : I.b ≤ 1/3) (p : Small e) (x : I.X) : I.X :=
  ⟨decode (I.shaped e x),(I.decode_shaped q p x).1⟩

theorem deform_cont : Continuous (I.deform q p) := by
  have a := I.C_cont
  have c : Continuous (I.shaped e) := by unfold shaped quintic; fun_prop
  have h (x : I.X) : I.shaped e x + 1 ≠ 0 := by
    have g := (I.shaped_bounds q p x).1
    linarith [cayley_one (x := I.a) ⟨I.lo,I.ab.le.trans I.hi⟩]
  exact ((c.sub continuous_const).div (c.add continuous_const) h).subtype_mk _

def direction (z : I.X × I.X) :=
  oddPart (cayley I.a) (cayley I.b) (cayley z.1.val) (cayley z.2.val)

theorem direction_cont : Continuous I.direction := by
  have a := I.C_cont
  have c : Continuous (fun z : I.X × I.X => cayley z.1.val) := a.comp continuous_fst
  have d : Continuous (fun z : I.X × I.X => cayley z.2.val) := a.comp continuous_snd
  exact (c.mul d).mul ((((c.pow 2).add (d.pow 2)).sub continuous_const).sub continuous_const)

theorem deform_bound (n : ℕ) (z : I.X × I.X) :
    I.K n (Prod.map (I.deform q p) (I.deform q p) z) ≤
      I.K (n+1) z + (-e/4)*I.direction z + 288*e^2 := by
  obtain ⟨x,y⟩ := z
  have a (x : I.X) : cayley (I.deform q p x).val = I.shaped e x :=
    (I.decode_shaped q p x).2
  rw [Prod.map_apply,to_costD,to_costD,distR,distR,
    coord (box (I.deform q p x)) (box (I.deform q p y)),coord (box x) (box y),a,a]
  exact quintic_cost (coordinate I.lo (I.ab.le.trans q)) (coordinate (I.lo.trans I.ab.le) q) p
    (coordinate (box x).1 (x.property.2.trans q)) (coordinate (box y).1 (y.property.2.trans q)) n

#print axioms deform_bound
end
end Passive.Ellipse.Rim
