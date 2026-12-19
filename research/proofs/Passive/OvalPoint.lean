import Passive.OvalCaps

namespace Passive.Ellipse
noncomputable section
open Charge MeasureTheory Filter Topology
variable {s e r : ℝ}

def pointAbel (e r : ℝ) (ν : Measure Angle) (x : Angle) :=
  ∫ y, wall e r x y ∂ν

theorem pair_source (a : Range e s) (j : ℕ) (x : Angle) :
    (∫ y, pairTerm e j x y ∂(source a).law) = P e s j * co j x / j := by
  cases j with
  | zero => simp [pairTerm]
  | succ j =>
    obtain ⟨h,g⟩ := (source a).moments j
    unfold pairTerm
    rw [integral_div,integral_add (integ (by fun_prop)) (integ (by fun_prop)),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,h,g]
    have p := a.lo
    have m : 0 < 1+e^(j+1) := by positivity
    simp only [source,mul_zero,add_zero]
    rw [mul_left_comm,mul_div_cancel₀ _ m.ne',mul_comm (co _ _)]

theorem abel_source (a : Range e s) (p : 0 ≤ r) (q : r < 1) (x : Angle) :
    HasSum (fun j : ℕ => r^j*(P e s j*co j x/j)) (pointAbel e r (source a).law x) := by
  let F (j : ℕ) (y : Angle) := r^j*pairTerm e j x y
  have b (j y) : ‖F j y‖ ≤ r^j*2 := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p j)]
    exact mul_le_mul_of_nonneg_left (pair_bound a.lo a.unit _ _ _) (pow_nonneg p j)
  have c (j) : Continuous (F j) := by unfold F pairTerm; fun_prop
  have t := sum_avg (μ := (source a).law) c ((summable_geometric_of_lt_one p q).mul_right 2)
    b (f := wall e r x) (wall_series a.lo a.unit p q x)
  simpa only [F,integral_const_mul,pair_source,pointAbel] using t

theorem abel_limit (a : Range e s) (x : Angle) :
    Tendsto (fun r => pointAbel e r (source a).law x) (𝓝[<] (1:ℝ)) (𝓝 (cross e s x)) := by
  let b := fun j : ℕ => P e s j*co j x/j
  let k := fun r : ℝ => ∑' j, r^j*b j
  have u := cross_series a x
  have c : ContinuousOn k (Set.Icc (0:ℝ) 1) := by
    refine continuousOn_tsum (f := fun j r => r^j*b j) (fun j => by fun_prop)
      u.summable.norm ?_
    intro j r h
    rw [norm_mul,Real.norm_eq_abs (r^j),abs_of_nonneg (pow_nonneg h.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.1 h.2)
  have m := (c 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto
  have n : 𝓝[<] (1:ℝ) ≤ 𝓝[Set.Icc 0 1] 1 :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
      (near_unit.mono fun _ h => ⟨h.1.le,h.2.le⟩))
  have d : k 1 = cross e s x := by simpa only [k,b,one_pow,one_mul] using u.tsum_eq
  rw [d] at m
  apply (m.mono_left n).congr'
  filter_upwards [near_unit] with r h
  exact (abel_source a h.1.le h.2 x).tsum_eq

#print axioms abel_limit
end
end Passive.Ellipse
