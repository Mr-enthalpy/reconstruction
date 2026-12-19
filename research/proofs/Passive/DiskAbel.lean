import Passive.OvalCaps
namespace Passive.Ellipse
noncomputable section
open MeasureTheory Charge Filter Topology
variable {r : ℝ}

theorem half_plane {z : ℂ} (h : ‖z‖ < 1) : 1/2 ≤ ((1-z)⁻¹).re := by
  have n : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by rw [← e,norm_one] at h; exact lt_irrefl _ h
  have u : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [Complex.inv_re,le_div_iff₀ (Complex.normSq_pos.mpr n)]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at *
  linarith

def trace (r : ℝ) (x : Angle) := ((1-(r:ℂ)*w x)⁻¹).re - 1

theorem trace_sum (l : 0 ≤ r) (u : r < 1) (x : Angle) :
    HasSum (fun j : ℕ => r^(j+1)*co (j+1) x) (trace r x) ∧ -(1/2) ≤ trace r x := by
  have z : ‖(r:ℂ)*w x‖ < 1 := by simpa [norm_mul,unit_w,abs_of_nonneg l] using u
  have h := Complex.reCLM.hasSum (hasSum_geometric_of_norm_lt_one z)
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one] at h
  constructor
  · simpa [trace,mul_pow,co,← Complex.ofReal_pow] using h
  · unfold trace; linarith [half_plane z]

variable (ν : Measure Angle) [IsProbabilityMeasure ν]

theorem abel_bound (l : 0 ≤ r) (u : r < 1) :
    ∃ B ≤ (1:ℝ)/2, HasSum (fun j : ℕ => r^(j+1)*(-cosMean ν (j+1))) B := by
  let F (j : ℕ) (x : Angle) := r^(j+1)*co (j+1) x
  have c (j) : Continuous (F j) := by unfold F; fun_prop
  have b (j x) : ‖F j x‖ ≤ r^j := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg l _)]
    exact (mul_le_of_le_one_right (pow_nonneg l _) (co_le _ _)).trans
      (pow_le_pow_of_le_one l u.le (by omega))
  have a := sum_avg (μ := ν) c (summable_geometric_of_lt_one l u) b
    (f := trace r) (fun x => (trace_sum l u x).1)
  have d : Continuous (trace r) := by
    have e : trace r = fun x => ∑' j, F j x := funext fun x => (trace_sum l u x).1.tsum_eq.symm
    rw [e]
    exact continuous_tsum c (summable_geometric_of_lt_one l u) b
  have g := integral_mono (μ := ν) (integrable_const (-(1/2):ℝ)) (integ d)
    (fun x => (trace_sum l u x).2)
  simp at g
  refine ⟨-(∫ x, trace r x ∂ν),neg_le.mp ?_,?_⟩
  · simpa using g
  · simpa only [F,integral_const_mul,cosMean,mul_neg] using a.neg

theorem cosine_obstruction {W : ℝ} (h : HasSum (fun j => -cosMean ν (j+1)) W)
    (p : ∀ j, 0 ≤ -cosMean ν (j+1)) : W ≤ 1/2 := by
  rw [← h.tsum_eq]
  apply h.summable.tsum_le_of_sum_le
  intro s
  have c : Continuous (fun r : ℝ => ∑ j ∈ s, r^(j+1)*(-cosMean ν (j+1))) := by fun_prop
  have a := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ)) (c.tendsto 1)
  simp only [one_pow,one_mul] at a
  apply le_of_tendsto a
  filter_upwards [near_unit] with r hr
  obtain ⟨B,b,g⟩ := abel_bound ν hr.1.le hr.2
  rw [← g.tsum_eq] at b
  exact (g.summable.sum_le_tsum s (fun j _ => mul_nonneg (pow_nonneg hr.1.le _) (p j))).trans b

#print axioms cosine_obstruction
end
end Passive.Ellipse
