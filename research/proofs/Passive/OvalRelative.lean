import Passive.OvalDrift

namespace Passive.Ellipse.Family
noncomputable section
open Threshold Set
variable (F : Family) {e : ℝ}

def stretch (e l a b : ℝ) :=
  let c := 1+l*e
  c-e*c^3*cubic a b + e^2*(2*c+c^5*fifth a b)

def rel (e : ℝ) := stretch e F.l F.a F.b*(1-F.a*F.b) -
  (1-image e F.l F.a*image e F.l F.b)

def alpha := F.l*(1+F.a*F.b) - (F.a^2+F.a*F.b+F.b^2-F.a^2*F.b^2)

def beta := (2+fifth F.a F.b-3*F.l*cubic F.a F.b)*(1-F.a*F.b)+
  F.a*W F.l F.b+speed F.l F.a*speed F.l F.b+W F.l F.a*F.b

theorem rel_eq (e : ℝ) : change e F.l F.a F.b = (F.b-F.a)*F.rel e := by
  unfold change rel stretch image flux move cubic fifth
  dsimp only
  ring

theorem stretch_exp (h : e ∈ Icc (0:ℝ) (1/64)) :
    Expansion e (stretch e F.l F.a F.b) 1 (F.l-cubic F.a F.b)
      (2+fifth F.a F.b-3*F.l*cubic F.a F.b) 190 := by
  have a : Range e F.a := ⟨h.1,h.2,F.lo,by linarith [F.ab,F.hi]⟩
  have b : Range e F.b := ⟨h.1,h.2,F.lo.trans F.ab.le,by linarith [F.hi]⟩
  have j := a.left
  have k := b.left
  have A := const_exp e (show |cubic F.a F.b| ≤ 3 by
    rw [abs_of_nonneg (by unfold cubic; positivity : 0 ≤ cubic F.a F.b)]; exact cubic_le a b)
  have B := const_exp e (show |fifth F.a F.b| ≤ 5 by
    rw [abs_of_nonneg (by unfold fifth; positivity : 0 ≤ fifth F.a F.b)]; exact fifth_le a b)
  have C : Expansion e (1+F.l*e) 1 F.l 0 2 := by
    refine ⟨0,by ring,?_⟩
    rw [abs_one,abs_of_nonneg F.p,abs_zero]; linarith [F.q]
  have l := h.1
  have u := a.unit
  have D := C.square l u
  have E := D.mul C l u
  have H := D.mul E l u
  have v := var_exp e
  have r := const_exp e (by norm_num : |(2:ℝ)| ≤ 2)
  have t := (C.sub ((v.mul E l u).mul A l u)).add
    ((v.square l u).mul ((r.mul C l u).add (H.mul B l u)) l u)
  unfold stretch
  convert t using 1 <;> ring

theorem rel_exp (h : e ∈ Icc (0:ℝ) (1/64)) :
    Expansion e (F.rel e) 0 F.alpha F.beta 2307 := by
  have A := image_exp h.1 h.2 F.p F.q F.lo (F.ab.le.trans F.hi)
  have B := image_exp h.1 h.2 F.p F.q (F.lo.trans F.ab.le) F.hi
  have D := const_exp e (by norm_num : |(1:ℝ)| ≤ 1)
  have E := const_exp e (show |1-F.a*F.b| ≤ 1 by
    rw [abs_le]; constructor <;> nlinarith [F.lo,F.ab,F.hi])
  have u : e ≤ 1 := by linarith [h.2]
  have t := ((F.stretch_exp h).mul E h.1 u).sub (D.sub (A.mul B h.1 u))
  unfold rel alpha beta
  unfold speed cubic at t ⊢
  convert t using 1 <;> ring

#print axioms rel_eq
#print axioms rel_exp
end
end Passive.Ellipse.Family
