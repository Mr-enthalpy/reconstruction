import Passive.OvalRadius

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set

structure Rim where
  a : ℝ
  b : ℝ
  lo : 0 ≤ a
  ab : a < b
  hi : b ≤ 1/2

namespace Rim
variable (I : Rim)
abbrev X := ↥(Icc I.a I.b)

def K : Costs I.X := costs I.a I.b ⟨fun z => disk z.1.val z.2.val,by
  unfold disk
  apply Continuous.log (by fun_prop)
  intro z
  exact (sep (I.lo.trans z.1.property.1) (z.1.property.2.trans I.hi)
    (I.lo.trans z.2.property.1) (z.2.property.2.trans I.hi)).ne'⟩

def V := infimum I.K
def R := radius I.a I.b
theorem pos : 0 < I.R := radius_pos I.lo I.ab I.hi
theorem half : I.R ≤ 1/2 := (radius_range I.lo I.ab.le I.hi).2.trans I.hi
def normal : Rim := ⟨0,I.R,le_rfl,I.pos,I.half⟩

theorem finite : ∃ B, feasible I.K B := by
  obtain ⟨p,U,_,_,_,g⟩ := Charge.oval_masses (η := 0) (t := 1) I.lo I.ab I.hi
    le_rfl zero_lt_one zero_le_one le_rfl
  let J : Costs Charge.Angle := fun n =>
    ⟨Charge.kernel (Charge.arcX I.a I.b) (Charge.arcX I.a I.b) n,
      (Charge.kernel (Charge.arcX I.a I.b) (Charge.arcX I.a I.b) n).continuous⟩
  have ok : feasible J U := by
    refine ⟨(p.1 : Measure Charge.Angle),inferInstance,fun n => ?_⟩
    have l := (g n).1
    rw [Charge.part,ProbabilityMeasure.toMeasure_prod] at l
    exact l
  let f : Charge.Angle → I.X := fun z => ⟨Arc.point I.a I.b z.val, Arc.inside I.ab z.val⟩
  have cf : Continuous f := by unfold f Arc.point; fun_prop
  refine ⟨U+1,push cf ?_ ok⟩
  intro n z
  have l (y) := I.lo.trans (f y).property.1
  have u (y) := (f y).property.2.trans I.hi
  have m : disk (f z.1) (f z.2) ≤ 1 :=
    (log_nonpos (sep (l _) (u _) (l _) (u _)).le
      (sub_le_self _ (mul_nonneg (l _) (l _)))).trans zero_le_one
  exact trial_bound n m _ _

theorem mono : StrictMonoOn (radius I.a) (Icc I.a I.b) := by
  intro x hx y hy lt
  have c : 0 < 1-I.a^2 := by nlinarith [I.lo,I.ab,I.hi]
  have d (t : ℝ) (h : t ∈ Icc I.a I.b) :=
    sep I.lo (I.ab.le.trans I.hi) (I.lo.trans h.1) (h.2.trans I.hi)
  apply sub_pos.mp
  rw [(radius_diff I.lo hy.1 (hy.2.trans I.hi) hx.1 (hx.2.trans I.hi)).1]
  exact div_pos (mul_pos (sub_pos.mpr lt) c) (mul_pos (d y hy) (d x hx))

def shift (x : I.X) : I.normal.X :=
  ⟨radius I.a x.val,(radius_range I.lo x.property.1 (x.property.2.trans I.hi)).1,
    I.mono.monotoneOn x.property (right_mem_Icc.mpr I.ab.le) x.property.2⟩

theorem continuous_shift : Continuous I.shift := by
  unfold shift radius
  apply Continuous.subtype_mk
  exact (by fun_prop : Continuous (fun x : I.X => x.val-I.a)).div (by fun_prop)
    fun x => (sep I.lo (I.ab.le.trans I.hi) (I.lo.trans x.property.1)
      (x.property.2.trans I.hi)).ne'

theorem bijective : Function.Bijective I.shift := by
  refine ⟨fun x y h => Subtype.ext (I.mono.injOn x.property y.property (congrArg Subtype.val h)),?_⟩
  intro y
  have c : ContinuousOn (radius I.a) (Icc I.a I.b) := by
    unfold radius
    exact (continuousOn_id.sub continuousOn_const).div (by fun_prop)
      fun x hx => (sep I.lo (I.ab.le.trans I.hi) (I.lo.trans hx.1) (hx.2.trans I.hi)).ne'
  have h : y.val ∈ Icc (radius I.a I.a) (radius I.a I.b) := by
    rw [show radius I.a I.a = 0 by simp [radius]]
    exact y.property
  obtain ⟨x,hx,r⟩ := intermediate_value_Icc I.ab.le c h
  exact ⟨⟨x,hx⟩,Subtype.ext r⟩

def iso : I.X ≃ₜ I.normal.X :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective I.shift I.bijective) I.continuous_shift

theorem invariant : I.normal.V = I.V := by
  have e (n : ℕ) (z : I.X × I.X) : I.normal.K n (Prod.map I.iso I.iso z) = I.K n z :=
    disk_move I.lo z.1.property.1 (z.1.property.2.trans I.hi)
      z.2.property.1 (z.2.property.2.trans I.hi) n
  obtain ⟨_,a⟩ := I.finite
  obtain ⟨_,b⟩ := I.normal.finite
  have g (n : ℕ) (z : I.normal.X × I.normal.X) :
      I.K n (Prod.map I.iso.symm I.iso.symm z) = I.normal.K n z := by
    rw [← e]
    congr 1
    ext <;> simp
  have l := compare_inf I.iso.continuous (δ := 0) (J := I.normal.K)
    (fun n z => by rw [e,add_zero]) a
  have r := compare_inf I.iso.symm.continuous (δ := 0) (J := I.K)
    (fun n z => by rw [g,add_zero]) b
  unfold V
  linarith

#print axioms finite
#print axioms invariant
end Rim
end
end Passive.Ellipse
