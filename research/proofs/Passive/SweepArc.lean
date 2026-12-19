import Passive.SweepPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Passive.Sweep
noncomputable section
open Real Arc Set MeasureTheory
variable {c x : ℝ}

def bend (c x : ℝ) := 2*arccos (c*cos (x/2))
def jac (c x : ℝ) := c*sin (x/2) / √(1-(c*cos (x/2))^2)
def edge (u y : ℝ) := √((1-y)*max (u-y) 0)

theorem input (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) :
    -1 < c*cos (x/2) ∧ c*cos (x/2) < 1 := by
  constructor <;> nlinarith [neg_one_le_cos (x/2),cos_le_one (x/2)]

theorem jac_pos (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) : 0 < √(1-(c*cos (x/2))^2) := by
  obtain ⟨l,h⟩ := input hc cu x
  exact sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < c*cos (x/2)+1 by linarith)])

theorem bend_deriv (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) : HasDerivAt (bend c) (jac c x) x := by
  obtain ⟨l,h⟩ := input hc cu x
  have g := (((hasDerivAt_id' x).div_const 2).cos.const_mul c)
  have m := ((hasDerivAt_arccos l.ne' h.ne).comp x g).const_mul 2
  convert m using 1
  unfold jac
  ring

theorem bend_cos (hc : 0 ≤ c) (cu : c < 1) (x : ℝ) :
    cos (bend c x) = point (-1) (2*c^2-1) x := by
  obtain ⟨l,h⟩ := input hc cu x
  have e : cos x = 2*cos (x/2)^2 - 1 := by simpa only [show 2*(x/2) = x by ring] using cos_two_mul (x/2)
  rw [bend,cos_two_mul,cos_arccos l.le h.le,point,e]
  ring

theorem jac_edge (hc : 0 ≤ c) (cu : c < 1) (hx : x ∈ Icc 0 π) :
    edge (2*c^2-1) (cos (bend c x)) * jac c x = 2*c^2-1 - cos (bend c x) := by
  obtain ⟨l,h⟩ := input hc cu x
  have s := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1] : 0 ≤ x/2)
    (by linarith [hx.2,pi_pos])
  have e : cos (bend c x) = 2*(c*cos (x/2))^2-1 := by
    rw [bend,cos_two_mul,cos_arccos l.le h.le]
  have u : 2*c^2-1 - cos (bend c x) = 2*(c*sin (x/2))^2 := by
    rw [e]
    linear_combination -2*c^2*(sin_sq_add_cos_sq (x/2))
  have p := jac_pos hc cu x
  have q := (sqrt_pos.mp p).le
  rw [edge,u,max_eq_left (by positivity),e,show 1-(2*(c*cos (x/2))^2-1) =
    2*(1-(c*cos (x/2))^2) by ring,show 2*(1-(c*cos (x/2))^2)*(2*(c*sin (x/2))^2) =
    (2*√(1-(c*cos (x/2))^2)*(c*sin (x/2)))^2 by
      rw [mul_pow (2*√_) _ _,mul_pow 2 (√_) _,sq_sqrt q]; ring,sqrt_sq (by positivity),jac]
  rw [← mul_div_assoc,div_eq_iff p.ne']
  ring

#print axioms bend_deriv
#print axioms jac_edge
end
end Passive.Sweep
