import Passive.SweepFreeLog
import Passive.SweepContact

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Nodes
open scoped ComplexConjugate
variable {z w : ℂ}

theorem pair_product (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z-w‖ * ‖z-conj w‖ = 2*|z.re-w.re| := by
  have f (a : ℂ) (h : ‖a‖ = 1) : a*conj a = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
  have e : (z-w)*(z-conj w) = z * ((2*(z.re-w.re):ℝ):ℂ) := by
    rw [mul_sub (2:ℝ),Complex.ofReal_sub,← Complex.add_conj,← Complex.add_conj]
    linear_combination f w hw - f z hz
  rw [← norm_mul,e,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem chart_neg (a : ℝ) : chart (-a) = conj (chart a) := by
  apply Complex.ext <;> simp [chart,neg_div]

def pointPotential (z : ℂ) (t : ℝ) := log ‖z-chart t‖

theorem point_meas (z : ℂ) : Measurable (pointPotential z) := by
  have h : Measurable chart := by
    rw [show chart = fun x => (((1-x^2)/(1+x^2):ℝ):ℂ) + (((2*x)/(1+x^2):ℝ):ℂ)*Complex.I by
      funext x; exact (Complex.re_add_im (chart x)).symm]
    fun_prop
  unfold pointPotential
  fun_prop

theorem coordinate_range (hz : ‖z‖ = 1) : -1 ≤ -z.re ∧ -z.re ≤ 1 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  constructor <;> linarith [h.1,h.2]

theorem pair_point (hz : ‖z‖ = 1) :
    ∀ᵐ y ∂angles, pointPotential z (coord y) + pointPotential z (-coord y) = pairLog (-z.re) y := by
  filter_upwards [angle_pos,(circle_test (coordinate_range hz).1).1] with y hy p
  have e := pair_product hz (on_circle (coord y))
  rw [← chart_neg,(reflect y hy).1,proj,show z.re - -cos y.val = -(-z.re-cos y.val) by ring,
    abs_neg] at e
  have q : ‖z-chart (coord y)‖*‖z-chart (-coord y)‖ ≠ 0 :=
    e.symm ▸ (mul_pos (by norm_num : (0:ℝ) < 2) p).ne'
  rw [pointPotential,pointPotential,← log_mul (left_ne_zero_of_mul q) (right_ne_zero_of_mul q),
    e,log_mul (by norm_num) p.ne']
  rfl

theorem pair_potential (hz : ‖z‖ = 1) (p : Sweep.Profile)
    (i : Integrable (pointPotential z) p.pair) :
    2*logPot p.pair chart z = ∫ y, p.val y * pairLog (-z.re) y ∂angles := by
  have m := point_meas z
  have a := coord_meas
  have b := coord_meas.neg
  rw [Profile.pair,integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top,
    integrable_add_measure] at i
  have j := i.1.comp_measurable a
  have k := i.2.comp_measurable b
  change 2*(∫ t, pointPotential z t ∂p.pair) = _
  rw [Profile.pair,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    ← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul,integral_add_measure i.1 i.2,
    integral_map a.aemeasurable m.aestronglyMeasurable,
    integral_map b.aemeasurable m.aestronglyMeasurable]
  simp only [Function.comp_def] at j k
  rw [← integral_add j k,p.integral]
  apply integral_congr_ae
  filter_upwards [pair_point hz] with y hy
  exact congrArg (p.val y * ·) hy

#print axioms pair_product
#print axioms pair_potential
end
end Passive.Sweep
