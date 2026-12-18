import Passive.NodeIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Passive.Nodes
noncomputable section
open Real MeasureTheory Set Arc
variable {a b x y r t : ℝ}

theorem separation_angle (ab : a < b) (hx : x ∈ Icc (0:ℝ) π)
    (hy : y ∈ Icc (0:ℝ) π) (xy : x ≤ y) :
    (b-a)*((y-x)/π)^2 ≤ point a b x - point a b y := by
  have l : 0 ≤ (y-x)/2 := by linarith
  have u : (y-x)/2 ≤ π/2 := by linarith [hy.2,hx.1]
  have h : (y-x)/π ≤ sin ((y-x)/2) := by
    convert mul_le_sin l u using 1
    ring
  have g : sin ((y-x)/2) ≤ sin ((x+y)/2) := by
    rcases le_total ((x+y)/2) (π/2) with a₁|a₁
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) a₁ (by linarith [hx.1])
    · rw [← sin_pi_sub ((x+y)/2)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
        (by linarith [hy.2])
  have p : 0 ≤ (y-x)/π := div_nonneg (by linarith) pi_pos.le
  have z : point a b x-point a b y = (b-a)*(sin ((x+y)/2)*sin ((y-x)/2)) := by
    unfold point
    rw [show (a+b)/2+(b-a)/2*cos x-((a+b)/2+(b-a)/2*cos y) =
      (b-a)/2*(cos x-cos y) by ring,cos_sub_cos,
      show (x-y)/2 = -((y-x)/2) by ring,sin_neg]
    ring
  rw [z,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h.trans g) h p (p.trans (h.trans g)))
    (sub_nonneg.mpr ab.le)

theorem angle_distance (ab : a < b) (hx : x ∈ Icc (0:ℝ) π)
    (hy : y ∈ Icc (0:ℝ) π) (ux : |point a b x-t| ≤ r) (uy : |point a b y-t| ≤ r) :
    y-x ≤ √(2*r/(b-a))*π := by
  rw [← div_le_iff₀ pi_pos]
  rcases le_total x y with e|e
  · apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (sub_pos.mpr ab)]
    linarith [separation_angle ab hx hy e,(abs_le.mp ux).2,(abs_le.mp uy).1]
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) pi_pos.le) (sqrt_nonneg _)

theorem arcsine_mass (ab : a < b) (t r : ℝ) :
    law.real {x | |point a b x-t| ≤ r} ≤ 2*√(2/(b-a))*√r := by
  let E := {x | |point a b x-t| ≤ r}
  have m : MeasurableSet E := measurableSet_le (by unfold point; fun_prop) measurable_const
  have q : law.real E = π⁻¹ * volume.real (E ∩ Ioc 0 π) := by
    rw [law,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),Measure.restrict_apply m]
    rfl
  rw [show {x | |point a b x-t| ≤ r} = E from rfl,q]
  rcases (E ∩ Ioc 0 π).eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,measureReal_empty,mul_zero]
    positivity
  let L := √(2*r/(b-a))*π
  have h : E ∩ Ioc 0 π ⊆ Icc (y-L) (y+L) := by
    intro x hx
    have g := angle_distance ab (Ioc_subset_Icc_self hx.2) (Ioc_subset_Icc_self hy.2)
      (t := t) (r := r) hx.1 hy.1
    have f := angle_distance ab (Ioc_subset_Icc_self hy.2) (Ioc_subset_Icc_self hx.2)
      (t := t) (r := r) hy.1 hx.1
    unfold L
    constructor <;> linarith
  apply (mul_le_mul_of_nonneg_left (measureReal_mono (μ := volume) h (by rw [Real.volume_Icc]; finiteness)) (by positivity : 0 ≤ π⁻¹)).trans
  have lp : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc,max_eq_left (by linarith),show y+L-(y-L) = 2*L by ring]
  unfold L
  rw [show 2*r/(b-a) = 2/(b-a)*r by ring,sqrt_mul (div_nonneg (by norm_num) (by linarith))]
  exact le_of_eq (by field_simp)

#print axioms separation_angle
#print axioms arcsine_mass
end
end Passive.Nodes
