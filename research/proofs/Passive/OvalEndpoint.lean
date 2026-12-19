import Passive.OvalDeform
import Passive.Threshold

namespace Passive.Ellipse
noncomputable section
open Threshold
variable {e l t : ℝ}

def flux (e l t : ℝ) := (1+l*e)*t
def image (e l t : ℝ) := move e (flux e l t)
def speed (l t : ℝ) := l*t-t^3

theorem image_exp (lo : 0 ≤ e) (hi : e ≤ 1/64)
    (p : 0 ≤ l) (q : l ≤ 1) (a : 0 ≤ t) (b : t ≤ 1/4) :
    Expansion e (image e l t) t (speed l t) (W l t) 46 := by
  have u : e ≤ 1 := by linarith
  have j : Expansion e (flux e l t) t (l*t) 0 2 := by
    refine ⟨0,by unfold flux; ring,?_⟩
    rw [abs_of_nonneg a,abs_of_nonneg (by positivity : 0 ≤ l*t),abs_zero]
    nlinarith
  have f := j.square lo u
  have g := f.mul j lo u
  have r := f.mul g lo u
  have c := const_exp e (by norm_num : |(2:ℝ)| ≤ 2)
  have v := var_exp e
  have h := (j.sub (v.mul g lo u)).add
    ((v.square lo u).mul ((c.mul j lo u).add r) lo u)
  rw [image,move,show flux e l t ^ 5 = flux e l t ^ 2 * (flux e l t ^ 2 * flux e l t) by ring,
    show flux e l t ^ 3 = flux e l t ^ 2 * flux e l t by ring]
  unfold speed W
  convert h using 1 <;> ring

def change (e l a b : ℝ) :=
  (image e l b-image e l a)*(1-a*b) - (b-a)*(1-image e l a*image e l b)

def firstChange (l a b : ℝ) := (b-a)*(1+a*b)*(l-critical a b)
def secondChange (l a b : ℝ) :=
  (W l b-W l a)*(1-a*b)+(b-a)*(a*W l b+speed l a*speed l b+W l a*b)

theorem change_exp {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1/4)
    (lo : 0 ≤ e) (hi : e ≤ 1/64) (p : 0 ≤ l) (q : l ≤ 1) :
    Expansion e (change e l a b) 0 (firstChange l a b) (secondChange l a b) 2209 := by
  have u : e ≤ 1 := by linarith
  have A := image_exp lo hi p q ha (ab.le.trans hb)
  have B := image_exp lo hi p q (ha.trans ab.le) hb
  have c := const_exp e (by norm_num : |(1:ℝ)| ≤ 1)
  have d := const_exp e (show |1-a*b| ≤ 1 by rw [abs_le]; constructor <;> nlinarith)
  have g := const_exp e (show |b-a| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have h := ((B.sub A).mul d lo u).sub (g.mul (c.sub (A.mul B lo u)) lo u)
  have n : 0 < 1+a*b := by nlinarith
  unfold change firstChange secondChange speed critical
  unfold speed at h
  have j : 0 < 1+b*a := by nlinarith
  convert h using 1 <;> field_simp [n.ne',j.ne'] <;> ring

#print axioms image_exp
#print axioms change_exp
end
end Passive.Ellipse
