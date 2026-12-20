import Passive.RimReciprocity
import Passive.RimMass

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology
variable (E : Band) {v : Param} {u : ℕ → Param}

theorem density_error (y : Phase) :
    0 ≤ E.ratio rightEnd - E.q rightEnd y ∧
    E.ratio rightEnd - E.q rightEnd y ≤ 2*(1-cos y.val) := by
  have c := E.cR
  have b := E.retained_cont
  let F := fun x => E.R (rightEnd,x)*E.p (rightEnd,x)
  let G := fun x => E.retained ((rightEnd,x),y)*E.p (rightEnd,x)
  have j : Integrable (fun x => F x-G x) angles :=
    int _ (by unfold F G; fun_prop)
  have r (x) : 0 ≤ F x-G x ∧ F x-G x ≤ 2*(1-cos y.val)*E.p (rightEnd,x) := by
    have p := E.pos (rightEnd,x)
    unfold F G
    rw [← sub_mul,R,retained,kept,sub_sub_cancel]
    have h := cos_le_one y.val
    refine ⟨mul_nonneg (positive (E.t_lo x) (E.t_hi x) le_rfl h).1 p,
      mul_le_mul_of_nonneg_right ?_ p⟩
    change free 1 (E.t x) (cos y.val) ≤ _
    rw [free,edge_end h]
    exact mul_le_mul_of_nonneg_right (edge_coeff_le (E.t_lo x) (E.t_hi x) h rightEnd)
      (sub_nonneg.mpr h)
  change 0 ≤ (∫ x, F x ∂angles) - ∫ x, G x ∂angles ∧
    (∫ x, F x ∂angles) - (∫ x, G x ∂angles) ≤ _
  rw [← integral_sub (int _ (by unfold F; fun_prop)) (int _ (by unfold G; fun_prop))]
  have g := integral_mono j ((int (fun x => E.p (rightEnd,x)) (by fun_prop)).const_mul _)
    (fun x => (r x).2)
  rw [integral_const_mul,E.stationary.1,mul_one] at g
  exact ⟨integral_nonneg fun x => (r x).1,g⟩

theorem defect_bounds (l : -1 < v.val) :
    (E.ratio rightEnd - 2*(1-v.val))*E.level v ≤ E.exponent v-E.exponent rightEnd ∧
    E.exponent v-E.exponent rightEnd ≤ E.ratio rightEnd * E.level v := by
  have d := E.deficit_int v
  have b := product_int (E.q_cont rightEnd) d
  rw [E.exponent_gap,← E.deficit_mean v,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono (d.const_mul _) b
    intro y
    obtain ⟨a,p⟩ := E.field_order v l y
    by_cases g : cos y.val ≤ v.val
    · simp [deficit,p g]
    exact mul_le_mul_of_nonneg_right (by linarith [(E.density_error y).2]) (sub_nonneg.mpr a)
  · apply integral_mono b (d.const_mul _)
    intro y
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp (E.density_error y).1)
      (sub_nonneg.mpr (E.field_order v l y).1)

theorem quadratic_limit (a : Approach u) :
    Tendsto (fun i => (E.exponent (u i)-E.exponent rightEnd) /
      (E.ratio rightEnd-E.ratio (u i))^2) atTop (𝓝 (E.ratio rightEnd/(8*E.moment))) := by
  have j := E.level_mass_limit a
  have r := j.const_mul (E.ratio rightEnd)
  have m := ((a.val.const_sub 1).const_mul 2).const_sub (E.ratio rightEnd)
  have b := m.mul j
  rw [sub_self,mul_zero,sub_zero,mul_one_div] at b
  rw [mul_one_div] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le b r
  · intro i
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (E.defect_bounds (v := u i) (by linarith [a.low i])).1
      (sq_nonneg _)
  · intro i
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (E.defect_bounds (v := u i) (by linarith [a.low i])).2
      (sq_nonneg _)

#print axioms defect_bounds
#print axioms quadratic_limit
end
end Passive.Sweep.Band
