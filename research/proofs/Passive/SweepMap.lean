import Passive.SweepRoot

namespace Passive.Sweep
noncomputable section
open Real Arc
variable {a b : ℝ} {z : ℂ}

def center (a b : ℝ) : ℂ := ((a:ℂ)+b)/2
def half (a b : ℝ) : ℂ := ((b:ℂ)-a)/2
def initial (a b : ℝ) (z : ℂ) := half a b / (z-center a b)
def pole (a b : ℝ) (z : ℂ) := small (initial a b z)
def branch (a b : ℝ) (z : ℂ) :=
  half a b / (2*pole a b z) * (1-pole a b z^2)

theorem far (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    3/4 ≤ ‖z-center a b‖ := by
  have e : ‖center a b‖ = (a+b)/2 := by
    rw [show center a b = (((a+b)/2:ℝ):ℂ) by unfold center; push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  linarith [norm_sub_norm_le z (center a b)]

theorem initial_bound (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    ‖initial a b z‖ ≤ 1/6 := by
  have e : ‖half a b‖ = (b-a)/2 := by
    rw [show half a b = (((b-a)/2:ℝ):ℂ) by unfold half; push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have h := far lo ab hi hz
  rw [initial,norm_div,e,div_le_iff₀ (by linarith)]
  linarith

theorem pole_cont (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    ContinuousAt (pole a b) z := by
  have q : ‖initial a b z‖ < 1 := by linarith [initial_bound lo ab hi hz]
  have ne : z-center a b ≠ 0 := norm_pos_iff.mp (by linarith [far lo ab hi hz])
  apply (small_cont q).comp (f := initial a b)
  unfold initial
  fun_prop (disch := assumption)

theorem center_eq (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    z-center a b = half a b / (2*pole a b z) * (1+pole a b z^2) ∧
    pole a b z ≠ 0 := by
  have q := quadratic (v := initial a b z) (by linarith [initial_bound lo ab hi hz])
  change initial a b z * (1+pole a b z^2) = 2*pole a b z at q
  have ne : z-center a b ≠ 0 := norm_pos_iff.mp (by linarith [far lo ab hi hz])
  have hn : half a b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast ab.ne')) (by norm_num)
  have p : pole a b z ≠ 0 := by
    intro e
    simp [e,initial,hn,ne] at q
  unfold initial at q
  refine ⟨?_,p⟩
  field_simp at q ⊢
  linear_combination -q

theorem branch_sq (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    branch a b z ^ 2 = (z-a)*(z-b) := by
  obtain ⟨q,p⟩ := center_eq lo ab hi hz
  rw [show (z-a)*(z-b) = (z-center a b)^2 - half a b^2 by unfold center half; ring,q,branch]
  field_simp
  ring

theorem jacobi (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) (x : ℝ) :
    Nodes.density (branch a b) z (point a b x) = series (pole a b z) x := by
  obtain ⟨q,p⟩ := center_eq lo ab hi hz
  have hn : half a b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast ab.ne')) (by norm_num)
  have eq : z-(point a b x:ℂ) = half a b / (2*pole a b z) * den (pole a b z) x := by
    rw [show z-(point a b x:ℂ) = z-center a b-half a b*cos x by
      unfold point center half; push_cast; ring,q,den]
    field_simp
    ring
  rw [Nodes.density,eq,branch,series,mul_div_mul_left _ _ (div_ne_zero hn (mul_ne_zero (by norm_num) p))]

#print axioms pole_cont
#print axioms branch_sq
#print axioms jacobi
end
end Passive.Sweep
