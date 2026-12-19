import Passive.OvalRatio

namespace Passive.Ellipse.Family
noncomputable section
open Real Set Threshold Rim Flow
variable (F : Family) {e : ℝ}

theorem site (t : F.initial.X) : Site t.val :=
  ⟨F.lo.trans t.property.1,t.property.2.trans F.hi⟩
theorem left : Site F.a := ⟨F.lo,F.ab.le.trans F.hi⟩
theorem right : Site F.b := ⟨F.lo.trans F.ab.le,F.hi⟩
theorem gainBox : Gain F.l := ⟨F.p,F.q⟩

def path (p : Small e) : Rim where
  a := step e F.l F.a
  b := step e F.l F.b
  lo := (box_step p F.gainBox F.left).1
  ab := strict p F.gainBox F.left F.right F.ab
  hi := (box_step p F.gainBox F.right).2

theorem symmetric (p : Small e) (q : Small (-e)) :
    2*F.initial.V ≤ (F.path p).V + (F.path q).V :=
  mid_energy ⟨(reflection p F.gainBox F.left).symm.le,(reflection p F.gainBox F.right).le⟩

def transport (p : Small e) (x : F.initial.X) : (F.path p).X :=
  let m : StrictMonoOn (step e F.l) (Icc F.a F.b) := by
    intro u hu v hv lt
    exact strict p F.gainBox (F.site ⟨u,hu⟩) (F.site ⟨v,hv⟩) lt
  ⟨step e F.l x.val,m.monotoneOn (left_mem_Icc.mpr F.ab.le) x.property x.property.1,
    m.monotoneOn x.property (right_mem_Icc.mpr F.ab.le) x.property.2⟩

theorem transport_cont (p : Small e) : Continuous (F.transport p) := by
  have v : Continuous (fun x : F.initial.X => first F.l x.val) := by
    unfold first
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x => ne_of_gt (by nlinarith [(F.site x).1,(F.site x).2])
  unfold transport step
  apply Continuous.subtype_mk
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => ne_of_gt (by linarith [denom p F.gainBox (F.site x)]))

#print axioms symmetric
#print axioms transport_cont
end
end Passive.Ellipse.Family
