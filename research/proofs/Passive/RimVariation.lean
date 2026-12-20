import Passive.RimTangent

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology Set
variable (E : Band) (v : Param) {u : ℕ → Param}

def changeK (x : Phase) := ∫ y,
  |E.retained ((rightEnd,x),y) - E.retained ((v,x),y)| ∂angles

theorem changeK_cont : Continuous (E.changeK v) := by
  have c := E.retained_cont
  apply cont angles (fun x y => |E.retained ((rightEnd,x),y)-E.retained ((v,x),y)|)
  unfold Function.uncurry
  fun_prop

theorem changeK_bound (x : Phase) :
    0 ≤ E.changeK v x ∧ E.changeK v x ≤ 3*(1-v.val) := by
  have c := E.retained_cont
  refine ⟨integral_nonneg fun _ => abs_nonneg _,?_⟩
  unfold changeK
  apply le_trans _ (le_of_eq (integral_const (μ := angles) (3*(1-v.val)) |>.trans (by simp)))
  exact integral_mono (int _ (by fun_prop)) (integrable_const _) fun y =>
    kept_diff (E.t_lo x) (E.t_hi x) (cos_le_one y.val) v

theorem changeK_limit (a : Approach u) (x : Phase) :
    Tendsto (fun i => E.changeK (u i) x/(1-(u i).val)) atTop (𝓝 0) := by
  let f := fun i (y : Phase) =>
    |E.retained ((rightEnd,x),y)-E.retained ((u i,x),y)| / (1-(u i).val)
  have c := E.retained_cont
  have b (i) : ∀ᵐ y ∂angles, ‖f i y‖ ≤ 3 := by
    filter_upwards with y
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_abs,abs_of_pos (a.pos i),div_le_iff₀ (a.pos i)]
    exact kept_diff (E.t_lo x) (E.t_hi x) (cos_le_one y.val) _
  have g : ∀ᵐ y ∂angles, Tendsto (fun i => f i y) atTop (𝓝 0) := by
    filter_upwards [angle_pos] with y hy
    have p : cos y.val < 1 := by
      simpa using strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) y.property hy
    have z := (a.diff (kept_deriv (E.t_lo x) (E.t_hi x) p)).abs
    rw [abs_zero] at z
    refine z.congr' (Eventually.of_forall fun i => ?_)
    rw [abs_div,abs_of_pos (a.pos i)]
    rfl
  have j := tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ))
    (fun i => (int (f i) (by unfold f; fun_prop)).aestronglyMeasurable)
    (integrable_const _) b g
  simpa only [f,changeK,integral_div,integral_zero] using j

theorem integrated_change (a : Approach u) :
    Tendsto (fun i => (∫ x, E.changeK (u i) x ∂angles)/(1-(u i).val)) atTop (𝓝 0) := by
  let f := fun i x => E.changeK (u i) x/(1-(u i).val)
  have b (i) : ∀ᵐ x ∂angles, ‖f i x‖ ≤ 3 := by
    filter_upwards with x
    obtain ⟨l,h⟩ := E.changeK_bound (u i) x
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg l,abs_of_pos (a.pos i),div_le_iff₀ (a.pos i)]
    exact h
  have j := tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ))
    (fun i => ((E.changeK_cont (u i)).div_const (1-(u i).val)).aestronglyMeasurable)
    (integrable_const _) b (Eventually.of_forall (E.changeK_limit a))
  simpa only [integral_div,integral_zero] using j

#print axioms integrated_change
end
end Passive.Sweep.Band
