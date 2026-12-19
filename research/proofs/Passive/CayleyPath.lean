import Passive.CayleyCost

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set Warp
variable (I : Rim) {e : ℝ}

theorem C_cont : Continuous (fun x : I.X => cayley x.val) := by
  unfold cayley
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => ne_of_gt (by linarith [(box x).2]))

theorem warp_mono (q : I.b ≤ 1/3) (p : Warp.Small e) :
    StrictMonoOn (Warp.move e) (Icc I.a I.b) := by
  intro x hx y hy l
  have a := I.lo.trans hx.1
  have b := hx.2.trans q
  have c := I.lo.trans hy.1
  have d := hy.2.trans q
  have j : cayley x < cayley y := lt_of_not_ge (fun h =>
    l.not_ge ((cayley_le ⟨c,by linarith⟩ ⟨a,by linarith⟩).mp h))
  have h := Warp.strict p (coordinate a b) (coordinate c d) j
  apply lt_of_not_ge
  intro k
  have g := (cayley_le (spec p c d).1 (spec p a b).1).mpr k
  rw [(spec p c d).2,(spec p a b).2] at g
  exact h.not_ge g

def warp (q : I.b ≤ 1/3) (p : Warp.Small e) : Rim :=
  ⟨Warp.move e I.a,Warp.move e I.b,(spec p I.lo (I.ab.le.trans q)).1.1,
    I.warp_mono q p (left_mem_Icc.mpr I.ab.le) (right_mem_Icc.mpr I.ab.le) I.ab,
    (spec p (I.lo.trans I.ab.le) q).1.2⟩

def send (q : I.b ≤ 1/3) (p : Warp.Small e) (x : I.X) : (I.warp q p).X :=
  ⟨Warp.move e x.val,
    (I.warp_mono q p).monotoneOn (left_mem_Icc.mpr I.ab.le) x.property x.property.1,
    (I.warp_mono q p).monotoneOn x.property (right_mem_Icc.mpr I.ab.le) x.property.2⟩

theorem send_cont (q : I.b ≤ 1/3) (p : Warp.Small e) : Continuous (I.send q p) := by
  have c := I.C_cont
  have d : Continuous (fun x : I.X => Warp.cubic e (cayley x.val)) := by unfold Warp.cubic; fun_prop
  unfold send Warp.move decode
  apply Continuous.subtype_mk
  exact Continuous.div (d.sub continuous_const) (d.add continuous_const) fun x => ne_of_gt (by
    linarith [(Warp.range p (coordinate (box x).1 (x.property.2.trans q))).1])

theorem warp_bridge (a : I.a = 0) (q : I.b ≤ 1/3) (p : Warp.Small e) (u : Warp.Small (-e)) :
    Bridge (I.warp q p) (I.warp q u) I := by
  unfold Bridge warp
  dsimp only
  rw [(spec p I.lo (I.ab.le.trans q)).2,(spec u I.lo (I.ab.le.trans q)).2,
    (spec p (I.lo.trans I.ab.le) q).2,(spec u (I.lo.trans I.ab.le) q).2]
  constructor
  · simp [a,cayley,Warp.cubic]
  unfold Warp.cubic
  linarith [sq_nonneg (cayley I.b*e*(cayley I.b^2-1))]

#print axioms warp_bridge
end
end Passive.Ellipse.Rim
