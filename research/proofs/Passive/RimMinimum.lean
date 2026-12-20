import Passive.RimIdentify
import Passive.RimPoisson

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Set Ellipse Ellipse.Rim
variable (E : Band)

def diskRim : Rim := ⟨E.a,E.b,E.lo,E.ab,by linarith [E.hi]⟩
def mapLine (x : Phase) : E.diskRim.X := ⟨E.t x,Arc.inside E.ab x.val⟩
def equilibrium := (E.line rightEnd).lawP.map E.mapLine

theorem map_cont : Continuous E.mapLine := E.ct.subtype_mk _
instance : IsProbabilityMeasure E.equilibrium :=
  Measure.isProbabilityMeasure_map E.map_cont.measurable.aemeasurable

theorem distinct (x : Phase) : ∀ᵐ y ∂angles, E.t x ≠ E.t y := by
  filter_upwards [(singular x.val).1] with y hy
  rw [den_circle] at hy
  intro e
  have c : cos x.val = cos y.val := by
    unfold t Arc.point at e
    apply mul_left_cancel₀ (sub_pos.mpr E.ab).ne'
    linarith
  simp [ray,c] at hy

theorem disk_entry (x y : Phase) (h : E.t x ≠ E.t y) (n : ℕ) :
    E.diskRim.K n (E.mapLine x,E.mapLine y) ≤
      log (1-E.t x*E.t y)-lineForm E x y := by
  have b : 0 < 1-E.t x*E.t y :=
    sep (E.t_lo x) (by linarith [E.t_hi x]) (E.t_lo y) (by linarith [E.t_hi y])
  have a := abs_pos.mpr (sub_ne_zero.mpr h)
  change cut n (disk (E.t x) (E.t y)) (E.t x) (E.t y) ≤ _
  rw [disk_cut n b]
  have j := log_le_log (div_pos a b) (le_max_right (exp (-(n:ℝ))) _)
  rw [log_div a.ne' b.ne'] at j
  unfold lineForm
  linarith

theorem disk_field (x : Phase) (n : ℕ) :
    (∫ y, E.diskRim.K n (E.mapLine x,E.mapLine y) ∂(E.line rightEnd).lawP) ≤ E.diskRim.V := by
  have v : E.diskRim.V = Long.limitValue E.a E.b := E.diskRim.elliptic
  let p := (E.line rightEnd).val
  have c : Continuous p := (E.line _).cont
  have d : Continuous (fun y => log (1-E.t x*E.t y)) :=
    (continuous_const.sub (continuous_const.mul E.ct)).log
      (fun y => (sep (E.t_lo x) (by linarith [E.t_hi x]) (E.t_lo y) (by linarith [E.t_hi y])).ne')
  have j : Integrable (fun y => p y * lineForm E x y) angles :=
    product_int c (line_int E.ab x.val)
  have w := E.map_cont
  have f : Continuous (fun y => E.diskRim.K n (E.mapLine x,E.mapLine y)) := by fun_prop
  rw [Profile.integral,v]
  refine le_trans (integral_mono_ae (int _ (c.mul f)) ((int _ (c.mul d)).sub j) ?_) ?_
  · filter_upwards [E.distinct x] with y hy
    rw [Pi.sub_apply,← mul_sub]
    exact mul_le_mul_of_nonneg_left (E.disk_entry x y hy n) ((E.line _).pos _)
  · rw [integral_sub' (int _ (c.mul d)) j]
    change (∫ y, (E.line rightEnd).val y * log (1-E.t x*E.t y) ∂angles) -
      pairWith (lineForm E) (E.line rightEnd).val x ≤ _
    rw [E.line_field,E.disk_test,E.offset_value]
    linarith

theorem minimize : E.diskRim.minimizing E.equilibrium := by
  intro n
  have a := E.map_cont
  have c : Continuous (Prod.map E.mapLine E.mapLine) :=
    (a.comp continuous_fst).prodMk (a.comp continuous_snd)
  let μ := (E.line rightEnd).lawP
  have i : Integrable (fun z => E.diskRim.K n (Prod.map E.mapLine E.mapLine z)) (μ.prod μ) :=
    ((E.diskRim.K n).continuous.comp c).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [costμ,equilibrium,Measure.map_prod_map _ _ a.measurable a.measurable,
    integral_map c.measurable.aemeasurable (E.diskRim.K n).continuous.aestronglyMeasurable,
    integral_prod _ i]
  have g := integral_mono i.integral_prod_left (integrable_const _) fun x => E.disk_field x n
  simpa [measureReal_def] using g

theorem rim_upper : E.diskRim.b ≤ 1/3 := E.hi.trans (by norm_num)

theorem ratio_end : E.ratio rightEnd = Long.onset E.a E.b := by
  have a : E.diskRim.R ≤ 1/3 :=
    (radius_range E.lo E.ab.le E.diskRim.hi).2.trans E.rim_upper
  have b := E.diskRim.peak_formula a E.minimize
  rw [peak,equilibrium,integral_map E.map_cont.measurable.aemeasurable
    E.diskRim.C_cont.aestronglyMeasurable,Profile.integral] at b
  refine Eq.trans ?_ b
  unfold ratio
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change weight 1 (E.t x)*_ = E.p (rightEnd,x)*cayley (E.t x)
  rw [weight,show distSq (E.t x) 1 = (1-E.t x)^2 by unfold distSq; ring,
    sqrt_sq (by linarith [E.t_hi x]),mul_comm,cayley]

#print axioms ratio_end

#print axioms minimize
end
end Passive.Sweep.Band
