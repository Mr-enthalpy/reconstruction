import Passive.OvalResultant

namespace Passive.Ellipse
noncomputable section
open Real
variable {η s t v : ℝ}

def monomial (η s t v : ℝ) (j : ℕ) := -(v^j * P η s j * P η t j) / j

theorem power_log {x : ℂ} (h : ‖x‖ < 1) :
    HasSum (fun j : ℕ => -(x^j).re / j) (log ‖1-x‖) := by
  have e := (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log h)).neg
  simpa only [Complex.reCLM_apply,Complex.neg_re,Complex.log_re,Complex.div_natCast_re,
    neg_neg,neg_div] using e

theorem series_log (a : Range η s) (b : Range η t) (p : 0 ≤ v) (h : v ≤ 1) :
    HasSum (monomial η s t v) (log (block η s t v)) := by
  obtain ⟨x,y,e,f,hx,hy⟩ := root_pair a
  obtain ⟨z,w,g,i,hz,hw⟩ := root_pair b
  have q {c d : ℂ} (u : ‖c‖ ≤ 65/256) (l : ‖d‖ ≤ 65/256) : ‖v*c*d‖ < 1 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h u (norm_nonneg _) zero_le_one) l
      (norm_nonneg _) (by norm_num)) (by norm_num)
  have n {c : ℂ} (k : ‖c‖ < 1) : ‖1-c‖ ≠ 0 := by
    intro l
    have m := sub_eq_zero.mp (norm_eq_zero.mp l)
    rw [← m,norm_one] at k
    exact lt_irrefl _ k
  have l := (((power_log (q hx hz)).add (power_log (q hy hz))).add
    (power_log (q hx hw))).add (power_log (q hy hw))
  have eq : log (block η s t v) = log ‖((block η s t v):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [block_pos a b p h])]
  rw [eq,product e f g i v,norm_mul,norm_mul,norm_mul,log_mul
    (mul_ne_zero (mul_ne_zero (n (q hx hz)) (n (q hy hz))) (n (q hx hw))) (n (q hy hw)),
    log_mul (mul_ne_zero (n (q hx hz)) (n (q hy hz))) (n (q hx hw)),
    log_mul (n (q hx hz)) (n (q hy hz))]
  convert l using 1
  funext j
  have m : ((v^j * P η s j * P η t j:ℝ):ℂ) =
      (v*x*z)^j + (v*y*z)^j + (v*x*w)^j + (v*y*w)^j := by
    push_cast
    rw [powers e f,powers g i]
    simp only [mul_pow]
    ring
  have r := congrArg Complex.re m
  simp only [Complex.ofReal_re,Complex.add_re] at r
  unfold monomial
  rw [r]
  ring

#print axioms series_log
end
end Passive.Ellipse
