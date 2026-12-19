import Passive.SweepLog

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc Nodes

def ray (x : ℝ) := (cos x:ℂ)

theorem ray_bound (x : ℝ) : ‖ray x‖ ≤ 1 := by
  rw [ray,Complex.norm_real,Real.norm_eq_abs]
  exact abs_cos_le_one _

theorem ray_profile (y : ℝ) : Nodes.Profile (2*√2) (masses law ray (ray y)) := by
  refine ⟨(monotone_mass _ _ _).measurable,fun u _ => ⟨measureReal_nonneg,?_⟩⟩
  have p := arcsine_mass (a := -1) (b := 1) (by norm_num) (cos y) (radius u)
  have e : disk ray (ray y) (radius u) =
      {x | |point (-1) 1 x-cos y| ≤ radius u} := by
    ext x
    change ‖ray y-ray x‖ ≤ _ ↔ _
    rw [ray,ray,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    norm_num [point]
  rw [masses,e]
  refine p.trans (le_of_eq ?_)
  rw [show (2:ℝ)/(1- -1) = 1 by norm_num,sqrt_one,mul_one,radius,show -2*u = -u + -u by ring,
    exp_add,← sq,sqrt_mul (by norm_num),sqrt_sq (exp_pos _).le,mul_assoc]

theorem den_circle (y x : ℝ) : ‖den (phase y) x‖ = 2*‖ray y-ray x‖ := by
  have h : den (phase y) x = phase y * 2 * (ray y-ray x) := by
    unfold den ray
    linear_combination phase y * (circle_pair y).1 - (circle_pair y).2
  rw [h,norm_mul,norm_mul,unit_phase,one_mul,Complex.norm_ofNat]

theorem singular (y : ℝ) :
    (∀ᵐ x ∂angles, 0 < ‖den (phase y) x.val‖) ∧
    Integrable (fun x => log ‖den (phase y) x.val‖) angles := by
  have n := no_hit (ray_profile y)
  have m : Measurable ray := by unfold ray; fun_prop
  have i := (layer (ray_profile y) m
    (Filter.Eventually.of_forall ray_bound) (ray_bound y)).1
  rw [← angles_map] at n i
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_lt measurable_const (by fun_prop))] at n
  refine ⟨n.mono (fun x hx => by rw [den_circle]; exact mul_pos (by norm_num) hx),?_⟩
  apply ((integrable_const (log 2)).add (i.comp_measurable measurable_subtype_coe)).congr
  filter_upwards [n] with x hx
  simp only [Pi.add_apply,Function.comp_apply,den_circle,log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne']

#print axioms singular
end
end Passive.Sweep
