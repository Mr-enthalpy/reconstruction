import Passive.SweepStationary
import Passive.SweepDensity
import Passive.SweepCircle

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc

structure Band where
  a : ℝ
  b : ℝ
  lo : 0 ≤ a
  ab : a < b
  hi : b ≤ 1/4

namespace Band
variable (E : Band)

def t (x : Phase) := point E.a E.b x.val
def R (v : Param × Phase) := weight v.1.val (E.t v.2)
def retained (v : (Param × Phase) × Phase) := kept v.1.1.val (E.t v.1.2) (cos v.2.val)
def β (v : Phase × Phase) := arc E.a E.b v

theorem t_lo (x : Phase) : 0 ≤ E.t x := E.lo.trans (inside E.ab x.val).1
theorem t_hi (x : Phase) : E.t x ≤ 1/4 := (inside E.ab x.val).2.trans E.hi
theorem ct : Continuous E.t := by unfold t point; fun_prop
theorem cβ : Continuous E.β := arc_cont E.lo E.ab E.hi

theorem cR : Continuous E.R := by
  have c := E.ct
  unfold R weight
  have d : Continuous (fun v : Param × Phase => distSq (E.t v.2) v.1.val) := by
    unfold distSq
    fun_prop
  exact (continuous_const.add (c.comp continuous_snd)).div d.sqrt fun v =>
    (sqrt_pos.mpr (dist_pos (E.t_lo _) (E.t_hi _) v.1.property.2)).ne'

theorem retained_cont : Continuous E.retained := by
  have c := E.ct
  have r : Continuous (fun v : (Param × Phase) × Phase => E.R v.1) := E.cR.comp continuous_fst
  have d : Continuous (fun v : (Param × Phase) × Phase =>
      distSq (E.t v.1.2) (cos v.2.val)) := by unfold distSq; fun_prop
  have e : Continuous (fun v : (Param × Phase) × Phase =>
      edge v.1.1.val (cos v.2.val)) := by unfold edge; fun_prop
  have l : Continuous (fun v : (Param × Phase) × Phase => 2*E.t v.1.2) := by fun_prop
  exact r.sub (((r.mul l).div d (fun v =>
    (dist_pos (E.t_lo _) (E.t_hi _) (cos_le_one v.2.val)).ne')).mul e)

theorem retained_pos (v) : 0 < E.retained v :=
  (positive (E.t_lo v.1.2) (E.t_hi _) v.1.1.property.2 (cos_le_one v.2.val)).2

theorem retained_mass (v : Param × Phase) : (∫ y, E.retained (v,y) ∂angles) = 1 :=
  by
    unfold retained
    exact kept_mass (t := E.t v.2) (u := v.1.val)
      (E.t_lo v.2) (E.t_hi v.2) v.1.property.1 v.1.property.2

theorem βmass (x : Phase) : (∫ y, E.β (x,y) ∂angles) = 1 :=
  (density E.lo E.ab E.hi (unit_phase x.val)).2.1

def K : KernelFn where
  toFun v := ∫ y, E.retained (v.1,y) * E.β (y,v.2) ∂angles
  continuous_toFun := by
    have l := E.retained_cont
    have b := E.cβ
    apply cont angles (fun (v : (Param × Phase) × Phase) y => E.retained (v.1,y) * E.β (y,v.2))
    unfold Function.uncurry
    fun_prop

theorem row (u x) : (∫ y, entry E.K u x y ∂angles) = 1 := by
  let f := fun y w => E.retained ((u,x),w) * E.β (w,y)
  have l := E.retained_cont
  have b := E.cβ
  have cf : Continuous (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    cf.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ y, ∫ w, f y w ∂angles ∂angles) = 1
  rw [integral_integral_swap i]
  simp only [f,integral_const_mul,E.βmass,mul_one,E.retained_mass]

theorem bound (u x y) : |entry E.K u x y - 1| ≤ 2/5 := by
  have l := E.retained_cont
  have b := E.cβ
  let f := fun w => E.retained ((u,x),w)
  let g := fun w => f w * E.β (w,y)
  have i : Integrable f angles := int _ (by unfold f; fun_prop)
  have j : Integrable g angles := int _ (by unfold g f; fun_prop)
  have bd (w : Phase) : |E.β (w,y)-1| ≤ 2/5 :=
    (density E.lo E.ab E.hi (unit_phase w.val)).1 y
  change |(∫ w, g w ∂angles)-1| ≤ _
  have eq : (∫ w, f w ∂angles) = 1 := E.retained_mass _
  rw [← eq,← integral_sub j i,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have m := integral_mono (j.sub i).norm (i.mul_const (2/5:ℝ)) (fun w => by
    change ‖f w * E.β (w,y) - f w‖ ≤ _
    rw [← mul_sub_one,norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < f w from E.retained_pos _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bd w) (E.retained_pos _).le)
  rwa [integral_mul_const,eq,one_mul] at m

theorem markov : Markov angles E.K :=
  ⟨E.row,fun u x y => (E.bound u x y).trans (by norm_num)⟩

#print axioms markov
end Band
end
end Passive.Sweep
