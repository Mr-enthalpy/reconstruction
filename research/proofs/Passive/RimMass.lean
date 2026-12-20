import Passive.RimResponse

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology Set
variable (E : Band) {u : ℕ → Param} (a : Approach u)
include a

theorem frozen_limit :
    Tendsto (fun i => E.changeR (u i) rightEnd/(1-(u i).val)) atTop (𝓝 E.moment) := by
  let f := fun i x => (E.R (rightEnd,x)-E.R (u i,x))*E.p (u i,x)/(1-(u i).val)
  have c := E.cR
  have j (i) : Integrable (f i) angles := int _ (by unfold f; fun_prop)
  have b (i) : ∀ᵐ x ∂angles, ‖f i x‖ ≤ 5 := by
    filter_upwards with x
    have p := a.pos i
    obtain ⟨m₁,n₁⟩ := slope (E.t_lo x) (E.t_hi x)
      (show u i ≤ rightEnd from (u i).property.2)
    have m : weight (u i).val (E.t x) ≤ weight rightEnd.val (E.t x) := by
      have h : 0 ≤ rightEnd.val-(u i).val := p.le
      linarith [mul_nonneg h (E.t_lo x)]
    have n : weight rightEnd.val (E.t x)-weight (u i).val (E.t x) ≤ 3*(1-(u i).val) := by
      change _ ≤ 3*(rightEnd.val-(u i).val)
      exact n₁.trans (mul_le_of_le_one_right
        (mul_nonneg (by norm_num) (show 0 ≤ rightEnd.val-(u i).val from p.le))
        ((E.t_hi x).trans (by norm_num)))
    have w : 0 ≤ E.R (rightEnd,x)-E.R (u i,x) := sub_nonneg.mpr m
    have z : E.R (rightEnd,x)-E.R (u i,x) ≤ 3*(1-(u i).val) := n
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg w,abs_of_nonneg (E.pos _),
      abs_of_pos p,div_le_iff₀ p]
    exact (mul_le_mul z (E.bounded _).2 (E.pos _) (by positivity)).trans (le_of_eq (by ring))
  have g (x) : Tendsto (fun i => f i x) atTop (𝓝 (speed (E.t x) 1 * E.p (rightEnd,x))) := by
    have y := a.diff (weight_deriv (E.t_lo x) (E.t_hi x) le_rfl)
    have v : Tendsto (fun i => E.p (u i,x)) atTop (𝓝 (E.p (rightEnd,x))) :=
      (E.p.continuous.tendsto (rightEnd,x)).comp (a.tends.prodMk_nhds tendsto_const_nhds)
    refine (y.mul v).congr' (Eventually.of_forall fun i => ?_)
    rw [div_mul_eq_mul_div]
    rfl
  have z := tendsto_integral_of_dominated_convergence (fun _ => (5:ℝ))
    (fun i => (j i).aestronglyMeasurable) (integrable_const _) b (Eventually.of_forall g)
  simpa only [f,changeR,moment,integral_div] using z

theorem mass_limit :
    Tendsto (fun i => (E.ratio rightEnd-E.ratio (u i))/(1-(u i).val)) atTop (𝓝 E.moment) := by
  have g := (E.integrated_change a).const_mul 14
  have j := E.frozen_limit a
  have l := j.sub g
  have r := j.add g
  rw [mul_zero,sub_zero] at l
  rw [mul_zero,add_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l r
  · intro i
    dsimp only
    rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (E.small_mass (u i))).1]) (a.pos i).le
  · intro i
    dsimp only
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (E.small_mass (u i))).2]) (a.pos i).le

theorem moment_pos : 0 < E.moment := by
  have p : 0 < E.a+E.b := by linarith [E.lo,E.ab]
  refine lt_of_lt_of_le (by positivity : 0 < 5/108*(E.a+E.b)) (ge_of_tendsto (E.mass_limit a) ?_)
  filter_upwards with i
  rw [le_div_iff₀ (a.pos i)]
  exact (E.stability (show u i ≤ rightEnd from (u i).property.2)).1

theorem level_mass_limit :
    Tendsto (fun i => E.level (u i)/(E.ratio rightEnd-E.ratio (u i))^2) atTop
      (𝓝 (1/(8*E.moment))) := by
  have p := E.moment_pos a
  have z := (E.height_limit a).div ((E.mass_limit a).pow 2) (by positivity)
  rw [show E.moment/8/E.moment^2 = 1/(8*E.moment) by field_simp] at z
  refine z.congr' (Eventually.of_forall fun i => ?_)
  have v := a.pos i
  rw [Pi.div_apply,div_pow,div_div_div_cancel_right₀ (by positivity : (1-(u i).val)^2 ≠ 0)]

#print axioms mass_limit
#print axioms level_mass_limit
end
end Passive.Sweep.Band
