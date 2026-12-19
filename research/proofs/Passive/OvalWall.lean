import Passive.OvalCross

namespace Passive.Ellipse
noncomputable section
open Charge MeasureTheory
open Real (log)
open scoped ComplexConjugate
variable {e r : ℝ}

def diffMode (x y : Angle) := w x * conj (w y)
def sumMode (e : ℝ) (x y : Angle) := e * (w x*w y)
def wall (e r : ℝ) (x y : Angle) :=
  -log ‖1-r*diffMode x y‖ - log ‖1-r*sumMode e x y‖

theorem d_unit (x y : Angle) : ‖diffMode x y‖ = 1 := by
  rw [diffMode,norm_mul,Complex.norm_conj,unit_w,unit_w,one_mul]

theorem s_small (l : 0 ≤ e) (u : e ≤ 1) (x y : Angle) :
    ‖sumMode e x y‖ ≤ 1 := by
  rw [sumMode,norm_mul,norm_mul,unit_w,unit_w,one_mul,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg l]
  exact u

theorem wall_dist (e : ℝ) (x y : Angle) :
    ‖Oval.outer e x-Oval.outer e y‖ = ‖1-diffMode x y‖ * ‖1-sumMode e x y‖ := by
  have a : (1-diffMode x y)*w y = w y-w x := by
    unfold diffMode
    linear_combination -w x * w_pair y
  have b : Oval.outer e x-Oval.outer e y =
      (w y-w x)*conj (1-sumMode e x y) := by
    change Oval.stretch e (arcY x)-Oval.stretch e (arcY y) = _
    rw [show arcY x = -w x by simp [w],show arcY y = -w y by simp [w]]
    simp only [Oval.stretch,sumMode,map_neg,map_sub,map_one,map_mul,Complex.conj_ofReal]
    linear_combination -(e:ℂ)*conj (w y) * w_pair x + (e:ℂ)*conj (w x) * w_pair y
  rw [b,← a,norm_mul,norm_mul,unit_w,mul_one,Complex.norm_conj]

theorem smoothed {z : ℂ} (h : ‖z‖ ≤ 1) (p : 0 ≤ r) (q : r < 1) :
    ‖(r:ℂ)*z‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  exact (mul_le_of_le_one_right p h).trans_lt q

theorem smoothed_pos {z : ℂ} (h : ‖z‖ ≤ 1) (p : 0 ≤ r) (q : r < 1) :
    0 < ‖1-(r:ℂ)*z‖ := by
  have m := norm_sub_norm_le (1:ℂ) ((r:ℂ)*z)
  rw [norm_one] at m
  linarith [smoothed h p q]

theorem wall_cont (l : 0 ≤ e) (u : e ≤ 1) (p : 0 ≤ r) (q : r < 1) :
    Continuous (fun z : Angle × Angle => wall e r z.1 z.2) := by
  have g (f : Angle × Angle → ℂ) (cf : Continuous f) (h : ∀ x, ‖f x‖ ≤ 1) :
      Continuous (fun x => log ‖1-(r:ℂ)*f x‖) :=
    Continuous.log (by fun_prop) (fun x => (smoothed_pos (h x) p q).ne')
  have a := g (fun z => diffMode z.1 z.2) (by unfold diffMode; fun_prop)
    (fun z => (d_unit z.1 z.2).le)
  have b := g (fun z => sumMode e z.1 z.2) (by unfold sumMode; fun_prop)
    (fun z => s_small l u z.1 z.2)
  exact a.neg.sub b

def pairTerm (e : ℝ) (j : ℕ) (x y : Angle) :=
  ((1+e^j)*(co j x*co j y)+(1-e^j)*(si j x*si j y))/j

theorem wall_series (l : 0 ≤ e) (u : e ≤ 1) (p : 0 ≤ r) (q : r < 1)
    (x y : Angle) :
    HasSum (fun j => r^j*pairTerm e j x y) (wall e r x y) := by
  have g := (power_log (smoothed (d_unit x y).le p q)).neg.sub
    (power_log (smoothed (s_small l u x y) p q))
  convert g using 1
  funext j
  simp only [pairTerm,co,si,diffMode,sumMode,mul_pow,← map_pow,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

#print axioms wall_dist
#print axioms wall_series
end
end Passive.Ellipse
