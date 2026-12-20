import Passive.RimHeight

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Filter Topology Set
variable {u : ℕ → Param} {t : ℝ}

structure Approach (u : ℕ → Param) : Prop where
  low : ∀ i, 0 ≤ (u i).val
  high : ∀ i, (u i).val < 1
  tends : Tendsto u atTop (𝓝 rightEnd)

namespace Approach
variable (a : Approach u)
include a

theorem pos (i : ℕ) : 0 < 1-(u i).val := sub_pos.mpr (a.high i)

theorem val : Tendsto (fun i => (u i).val) atTop (𝓝 1) :=
  (continuous_subtype_val.tendsto rightEnd).comp a.tends

theorem diff {f : ℝ → ℝ} {d : ℝ} (j : HasDerivAt f d 1) :
    Tendsto (fun i => (f 1-f (u i).val)/(1-(u i).val)) atTop (𝓝 d) := by
  have b : Tendsto (fun i => (u i).val) atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨a.val,Eventually.of_forall fun i => (a.high i).ne⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp j).comp b).congr' (Eventually.of_forall fun i => ?_)
  rw [Function.comp_apply,slope_def_field,← neg_sub (f 1),← neg_sub 1,neg_div_neg_eq]

end Approach
namespace Band
variable (E : Band) (v : Param)

def level (v : Param) := (∫ w, E.total v (-1) w ∂angles)/2
def moment := ∫ w, speed (E.t w) 1 * E.p (rightEnd,w) ∂angles

theorem level_wall (l : -1 < v.val) (w : Phase) :
    E.total v (-1) w/2 = wall (E.t w) v.val * E.p (v,w) := by
  rw [E.total_formula l le_rfl (by norm_num),
    (arc_field (E.t_lo w) (E.t_hi w) l v.property.2 le_rfl (by norm_num)).2 l.le,
    base_wall (E.t_lo w) (E.t_hi w) l v.property.2]
  ring

theorem level_end : E.level rightEnd = 0 := by
  rw [level,← integral_div]
  simp_rw [E.level_wall rightEnd (by norm_num [rightEnd]),rightEnd,wall_end (E.t_hi _),zero_mul]
  simp

variable (a : Approach u)
include a

theorem height_limit :
    Tendsto (fun i => E.level (u i)/(1-(u i).val)^2) atTop (𝓝 (E.moment/8)) := by
  let f := fun i w => E.total (u i) (-1) w/2/(1-(u i).val)^2
  have e (i w) : f i w = wall (E.t w) (u i).val/(1-(u i).val)^2 * E.p (u i,w) := by
    unfold f
    rw [E.level_wall _ (by linarith [a.low i])]
    ring
  have j (i) : Integrable (f i) angles :=
    ((E.total_int (u i) le_rfl (by norm_num)).div_const _).div_const _
  have b (i) : ∀ᵐ w ∂angles, ‖f i w‖ ≤ 2 := by
    filter_upwards with w
    obtain ⟨l,h⟩ := wall_bounds (E.t_lo w) (E.t_hi w) (a.low i) (a.high i)
    rw [Real.norm_eq_abs,e,abs_mul,abs_of_nonneg l,abs_of_nonneg (E.pos _)]
    exact (mul_le_of_le_one_left (E.pos _) h).trans (by linarith [(E.bounded (u i,w)).2])
  have g (w) : Tendsto (fun i => f i w) atTop
      (𝓝 (speed (E.t w) 1 * E.p (rightEnd,w)/8)) := by
    simp_rw [e]
    rw [show speed (E.t w) 1 * E.p (rightEnd,w)/8 =
      speed (E.t w) 1 / 8 * E.p (rightEnd,w) by ring]
    exact (wall_limit (E.t_lo w) (E.t_hi w) a.low a.high a.val).mul
      ((E.p.continuous.tendsto (rightEnd,w)).comp (a.tends.prodMk_nhds tendsto_const_nhds))
  have z := tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    (fun i => (j i).aestronglyMeasurable) (integrable_const _) b (Eventually.of_forall g)
  simpa only [f,level,moment,integral_div] using z

#print axioms height_limit
end Band
end
end Passive.Sweep
