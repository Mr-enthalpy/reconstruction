import Passive.PhaseInterior
import Passive.LandenClosed

namespace Passive.Aperture.Centered
noncomputable section
open Real Coherent Ellipse
variable {b ε : ℝ}

theorem derivative (hb : 0 < b) (hu : b ≤ 1/4) :
    HasDerivAt (fun t => rapidity (b*exp t)) (b/(1-b^2)) 0 := by
  have k := ((hasDerivAt_id' (0:ℝ)).exp.const_mul b)
  have j := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add k).div
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub k) (by simp;linarith)
  have v := (j.log (by
    simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,exp_zero,mul_one]
    exact div_ne_zero (by linarith) (by linarith))).div_const 2
  convert v using 1
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,exp_zero,mul_one,zero_add,zero_sub]
  have u : 0 < 1-b^2 := by nlinarith
  have : 0 < 1-b := by linarith
  field_simp
  ring

theorem expansion (hb : 0 < b) (hu : b ≤ 1/4) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ (A : Centered) (D : DiskChart), A.charts D b →
      A.h < u → A.scale < u →
      |rapidity ‖D.ψ (-↑b)‖ - rapidity b - b/(1-b^2) * A.first b| ≤ ε*A.scale := by
  let M := 2+|seriesJ (-b)|
  have mp : 0 < M := by unfold M;positivity
  let a := min 1 (ε/(M+1))
  have ap : 0 < a := by unfold a;positivity
  have aq : a*(M+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < M+1)).mp (min_le_right _ _)
  obtain ⟨r,rp,v⟩ := interior hb hu ap
  obtain ⟨d,dp,w⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp (derivative hb hu)).def ap)
  refine ⟨min r (d/M),by positivity,?_⟩
  intro A D c h s
  have m := A.bounds.2.1
  let x := ‖D.ψ (-↑b)‖
  let t := log (x/b)
  have q : |t-A.first b| ≤ a*A.scale := v A D c (lt_min_iff.mp h).1 (lt_min_iff.mp s).1
  have y : |t| ≤ M*A.scale := by
    have f := abs_le.mp (A.first_bound hb hu)
    have i := abs_le.mp q
    have l := mul_le_mul_of_nonneg_right (show a ≤ 1 from min_le_left _ _) m
    unfold M
    rw [abs_le]
    constructor <;> linarith
  have z := w (y := t) (by
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt y (by rw [mul_comm];exact (lt_div_iff₀ mp).mp (lt_min_iff.mp s).2))
  have xp : 0 < x := D.positive c.1 (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb.ne'))
  have eq : b*exp t = x := by rw [show exp t = x/b from exp_log (div_pos xp hb),mul_div_cancel₀ _ hb.ne']
  simp only [zero_add,eq,exp_zero,mul_one,Real.norm_eq_abs,smul_eq_mul] at z
  have g : 0 < 1-b^2 := by nlinarith
  have f : |b/(1-b^2)| ≤ 1 := by
    rw [abs_of_pos (div_pos hb g),div_le_iff₀ g];nlinarith
  have j := mul_le_mul f q (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at j
  have i := abs_le.mp (z.trans (mul_le_mul_of_nonneg_left y ap.le))
  have k := abs_le.mp j
  change |rapidity x - _ - _| ≤ _
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right aq m]

#print axioms expansion
end
end Passive.Aperture.Centered
