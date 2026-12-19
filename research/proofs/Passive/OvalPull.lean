import Passive.OvalCost
import Passive.OvalInf

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set
variable {e a b : ℝ}

theorem continuous_P (e : ℝ) (j : ℕ) : Continuous (fun x => P e x j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp only [P]; fun_prop
  | one => simp only [P]; fun_prop
  | more n i j => simp only [P]; exact (continuous_id.mul j).sub (continuous_const.mul i)

structure Segment (e : ℝ) where
  a : ℝ
  b : ℝ
  ab : a < b
  low : Range e a
  high : Range e b

def costs (a b : ℝ) (R : C(↥(Icc a b) × ↥(Icc a b),ℝ)) : Costs ↥(Icc a b) :=
  fun n => ⟨fun z => cut n (R z) z.1.val z.2.val,by
    unfold cut
    exact (Continuous.log (by fun_prop)
      (fun _ => ne_of_gt ((exp_pos _).trans_le (le_max_left ..)))).neg⟩

namespace Segment
variable (S : Segment e)

abbrev X := ↥(Icc S.a S.b)
abbrev Y := ↥(Icc (move e S.a) (move e S.b))

theorem range {x : ℝ} (h : x ∈ Icc S.a S.b) : Range e x :=
  ⟨S.low.lo,S.low.hi,S.low.left.trans h.1,h.2.trans S.high.right⟩

theorem mono : StrictMonoOn (move e) (Icc S.a S.b) := by
  intro x hx y hy h
  apply sub_pos.mp
  rw [diff]
  exact mul_pos (sub_pos.mpr h) (lt_of_lt_of_le (by norm_num)
    (slope_pos (S.range hy) (S.range hx)))

theorem order : move e S.a < move e S.b :=
  S.mono (left_mem_Icc.mpr S.ab.le) (right_mem_Icc.mpr S.ab.le) S.ab

def transform (x : S.X) : S.Y :=
  ⟨move e x.val,S.mono.monotoneOn (left_mem_Icc.mpr S.ab.le) x.property x.property.1,
    S.mono.monotoneOn x.property (right_mem_Icc.mpr S.ab.le) x.property.2⟩

theorem bijective : Function.Bijective S.transform := by
  constructor
  · intro x y h
    exact Subtype.ext (S.mono.injOn x.property y.property (congrArg Subtype.val h))
  intro y
  have c : Continuous (move e) := by unfold move; fun_prop
  obtain ⟨x,h,r⟩ := intermediate_value_Icc S.ab.le c.continuousOn y.property
  exact ⟨⟨x,h⟩,Subtype.ext r⟩

def homeo : S.X ≃ₜ S.Y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective S.transform S.bijective)
    (show Continuous S.transform by unfold transform move; fun_prop)

def reg : C(S.X × S.X,ℝ) where
  toFun z := regular e z.1.val z.2.val 1
  continuous_toFun := by
    apply continuous_tsum (f := fun j (z : S.X × S.X) => term e z.1.val z.2.val 1 j)
      _ ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/15) (by norm_num)).mul_left (4*1))
    · exact fun j z => term_bound (S.range z.1.property) (S.range z.2.property) zero_le_one le_rfl j
    · intro j
      have c := continuous_P e j
      unfold term monomial
      fun_prop

def roundReg : C(S.Y × S.Y,ℝ) where
  toFun x := disk x.1.val x.2.val
  continuous_toFun := by
    unfold disk
    apply Continuous.log (by fun_prop)
    intro z
    have l := (move_range S.low).1
    have h := (move_range S.high).2
    have u := mul_le_mul (z.1.property.2.trans h) (z.2.property.2.trans h)
      (l.trans z.2.property.1) (by norm_num)
    linarith

def oval := costs S.a S.b S.reg
def round := costs (move e S.a) (move e S.b) S.roundReg

theorem close (n : ℕ) (z : S.X × S.X) :
    |S.oval n z - S.round n (Prod.map S.homeo S.homeo z)| ≤ 3649*e^3 :=
  clipped (S.range z.1.property) (S.range z.2.property) n

#print axioms order
#print axioms close
end Segment
end
end Passive.Ellipse
