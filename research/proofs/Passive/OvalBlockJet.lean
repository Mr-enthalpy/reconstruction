import Passive.OvalJet

namespace Passive.Ellipse
noncomputable section
variable {e s t v x y z : ℝ}

theorem Range.small (a : Range e s) : |s| ≤ 1 := by
  rw [abs_of_nonneg a.left]
  linarith [a.right]

theorem Range.unit (a : Range e s) : e ≤ 1 := by linarith [a.hi]

theorem block_exp (a : Range e s) (b : Range e t) (f : Expansion e v x y z 1) :
    Expansion e (block e s t v)
      (1-x*s*t) (-y*s*t+x^2*(s^2+t^2))
      (-2*x^2-(z+x^3)*s*t+2*x*y*(s^2+t^2)) 8 := by
  have l := a.lo
  have u := a.unit
  have S := const_exp e a.small
  have T := const_exp e b.small
  have I := const_exp e (by norm_num : |(1:ℝ)| ≤ 1)
  have V := var_exp e
  have X := f.square l u
  have G := X.mul (V.square l u) l u
  have F := (I.sub G).square l u
  have K := ((f.mul (I.add G) l u).mul S l u).mul T l u
  have D := (X.mul V l u).mul ((S.square l u).add (T.square l u)) l u
  have m := (F.sub K).add D
  simp only [mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one,sub_zero] at m
  unfold block
  convert m using 1 <;> ring

theorem numerator_exp (a : Range e s) (b : Range e t) :
    Expansion e (block e s t 1 * block e s t (e^2))
      (1-s*t) (s^2+t^2) (-2-s*t-(1-s*t)*s*t) 64 := by
  have f := block_exp a b (const_exp e (by norm_num : |(1:ℝ)| ≤ 1))
  have g := block_exp a b (v := e^2) (x := 0) (y := 0) (z := 1)
    (by simpa using (var_exp e).square a.lo a.unit)
  convert f.mul g a.lo a.unit using 1 <;> ring

theorem denominator_exp (a : Range e s) (b : Range e t) :
    Expansion e (block e s t e) 1 (-s*t) 0 8 := by
  convert block_exp a b (var_exp e) using 1 <;> ring

#print axioms numerator_exp
#print axioms denominator_exp
end
end Passive.Ellipse
