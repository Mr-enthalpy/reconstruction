import Passive.SweepPair

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Nodes
variable {E : Band} {k m : ℕ} {z : ℂ}

theorem Match.pair_int (s : E.Match k m) (hm : 0 < m) (hz : ‖z‖ = 1) :
    Integrable (pointPotential z) s.rest.pair := by
  have w := (s.laws.small E.lo E.ab E.hi).profile z hz.le
  have v : Nodes.Profile (costBound E.a E.b k m * √2) (masses s.rest.pair chart z) := by
    refine ⟨(monotone_mass _ _ _).measurable,fun u hu => ⟨measureReal_nonneg,?_⟩⟩
    have e : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (le_mul_of_one_le_left measureReal_nonneg e).trans
      ((le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) (show
        0 ≤ masses (E.μ s.arc) axis z u from measureReal_nonneg))).trans (w.box u hu).2)
  have h : Measurable chart := by
    rw [show chart = fun x => (((1-x^2)/(1+x^2):ℝ):ℂ) + (((2*x)/(1+x^2):ℝ):ℂ)*Complex.I by
      funext x; exact (Complex.re_add_im (chart x)).symm]
    fun_prop
  exact (layer v h (Filter.Eventually.of_forall fun i => (Nodes.on_circle i).le) hz.le).1

theorem Match.complement_log (s : E.Match k m) (hm : 0 < m) (hz : ‖z‖ = 1) :
    m * (2*logPot s.rest.pair chart z) =
    -(k:ℝ) * (∫ y, E.q s.arc y * pairLog (-z.re) y ∂angles) := by
  obtain ⟨l,h⟩ := coordinate_range hz
  have a := Sweep.pair_int l
  have i := product_int s.rest.cont a
  have j := product_int (E.q_cont s.arc) a
  rw [pair_potential hz _ (s.pair_int hm hz),neg_mul,eq_neg_iff_add_eq_zero,
    ← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) (j.const_mul _)]
  have e (y : Phase) : m * (s.rest.val y * pairLog (-z.re) y) +
      k * (E.q s.arc y * pairLog (-z.re) y) = ((k:ℝ)+m)*pairLog (-z.re) y := by
    rw [← mul_assoc,← mul_assoc,← add_mul,s.balance]
  simp_rw [e]
  rw [integral_const_mul,pair_zero l h,mul_zero]

theorem line_on_unit (E : Band) (u : Param) (hz : ‖z‖ = 1) :
    2*logPot (E.μ u) axis z = ∫ x, E.p (u,x) * log (distSq (E.t x) (-z.re)) ∂angles := by
  rw [logPot,μ,integral_map E.ct.measurable.aemeasurable
    (by unfold axis; fun_prop : Measurable (fun x => log ‖z-axis x‖)).aestronglyMeasurable,
    Profile.integral,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := Real.log_pow ‖z-↑(-E.t x)‖ 2
  rw [real_sq hz,Nat.cast_ofNat,Complex.ofReal_neg,show distSq (-E.t x) z.re =
    distSq (E.t x) (-z.re) by unfold distSq; ring] at h
  dsimp only [axis,line]
  rw [h]
  ring

#print axioms Match.complement_log
#print axioms line_on_unit
end
end Passive.Sweep.Band
