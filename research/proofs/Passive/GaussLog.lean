import Passive.GaussComparison

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set Filter Topology
variable {b : ℝ}

theorem rational_integral (p : 0 < b) (q : b < 1) :
    IntegrableOn (rational b) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), rational b x) = -log b/(1-b) := by
  let G := fun x : ℝ => (log (x+b)-log (x+1))/(1-b)
  have d (x : ℝ) (h : x ∈ Ici (0:ℝ)) : HasDerivAt G (rational b x) x := by
    have u : 0 < x+b := by linarith [show 0 ≤ x from h]
    have v : 0 < x+1 := by linarith
    have w := sub_pos.mpr q
    have a := ((hasDerivAt_id' x).add_const b).log u.ne'
    have c := ((hasDerivAt_id' x).add_const 1).log v.ne'
    convert (a.sub c).div_const (1-b) using 1
    unfold rational
    field_simp
    ring
  have g (x : ℝ) (h : x ∈ Ioi (0:ℝ)) : 0 ≤ rational b x := by
    have t : 0 < x := h
    unfold rational; positivity
  have k : Tendsto (fun x : ℝ => (b-1)/(x+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have v : Tendsto (fun x : ℝ => 1+(b-1)/(x+1)) atTop (𝓝 1) := by
    simpa using k.const_add 1
  have l : Tendsto G atTop (𝓝 0) := by
    have j := (v.log one_ne_zero).div_const (1-b)
    rw [log_one,zero_div] at j
    apply j.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
    have a : 0 < x+b := by positivity
    have c : 0 < x+1 := by positivity
    unfold G
    rw [← log_div a.ne' c.ne',show 1+(b-1)/(x+1) = (x+b)/(x+1) by field_simp; ring]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d g l,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d g l]
  simp [G,neg_div]

theorem log_bounds (p : 0 < b) (q : b < 1) :
    -log b ≤ P 1 b ∧ P 1 b ≤ -log b+1+π := by
  obtain ⟨i,v⟩ := rational_integral p q
  have j : IntegrableOn (weight 1 b) (Ioi 0) := (finite zero_lt_one p).integrableOn
  have l : IntegrableOn (weight 1 1) (Ioi 0) := (finite zero_lt_one zero_lt_one).integrableOn
  have t : IntegrableOn (weight b b) (Ioi 0) := (finite p p).integrableOn
  have d := integral_mono_ae i j ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx => (compare p (le_of_lt hx)).1)
  have e := integral_mono_ae j ((i.add l).add (t.const_mul b))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (compare p (le_of_lt hx)).2)
  have w : IntegrableOn (fun x => rational b x + weight 1 1 x) (Ioi 0) := i.add l
  simp only [Pi.add_apply] at e
  rw [integral_add w (t.const_mul b),integral_add i l,integral_const_mul,v,
    ← P,← P,← P,diag zero_lt_one,diag p,inv_one,one_mul,← mul_assoc,mul_inv_cancel₀ p.ne',
    one_mul] at e
  rw [v,← P] at d
  have u := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at u
  have r := mul_le_mul_of_nonneg_right u p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at r
  refine ⟨le_trans ?_ d,e.trans ?_⟩
  · rw [le_div_iff₀ (sub_pos.mpr q)]
    linarith [mul_nonpos_of_nonpos_of_nonneg (log_nonpos p.le q.le) p.le]
  have h : -log b/(1-b) ≤ -log b+1 := by
    rw [div_le_iff₀ (sub_pos.mpr q)]
    linarith
  linarith

#print axioms log_bounds
end
end Passive.Period
