import Passive.OvalWall

namespace Passive.Ellipse
noncomputable section
open Charge
open Real (log exp)
variable {e r : ℝ}

theorem factor_scale {z : ℂ} (l : ‖z‖ ≤ 1) (p : 0 ≤ r) (q : r < 1) :
    r*‖1-z‖ ≤ ‖1-(r:ℂ)*z‖ ∧ 1-r ≤ ‖1-(r:ℂ)*z‖ ∧
    ‖1-(r:ℂ)*z‖ ≤ ‖1-z‖ + (1-r) ∧ ‖1-(r:ℂ)*z‖ ≤ 2 := by
  have h : ‖(r:ℂ)*z‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_of_le_one_right p l
  have a := norm_sub_norm_le (1:ℂ) ((r:ℂ)*z)
  have b := norm_sub_le (1:ℂ) ((r:ℂ)*z)
  rw [norm_one] at a b
  refine ⟨?_,by linarith,?_,by linarith⟩
  · have m := (Complex.re_le_norm z).trans l
    have d : 0 ≤ 1+r-2*r*z.re := by nlinarith
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    linarith [mul_nonneg (sub_nonneg.mpr q.le) d]
  · have k := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) z ((r:ℂ)*z)
    have t : ‖z-(r:ℂ)*z‖ ≤ 1-r := by
      rw [show z-(r:ℂ)*z=(1-r)*z by ring, norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.le)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr q.le) l
    linarith

theorem wall_upper (l : 0 ≤ e) (u : e ≤ 1) (p : 0 < r) (q : r < 1)
    {n : ℕ} (hn : exp (-(n:ℝ)) ≤ (1-r)^2) (x y : Angle) :
    wall e r x y ≤ cap n (Oval.outer e x) (Oval.outer e y) - 2*log r := by
  have a := (d_unit x y).le
  have b := s_small l u x y
  have c := factor_scale a p.le q
  have d := factor_scale b p.le q
  let m := max (exp (-(n:ℝ))) ‖Oval.outer e x-Oval.outer e y‖
  have g : 0 < m := (Real.exp_pos _).trans_le (le_max_left ..)
  have j : r^2*m ≤ ‖1-(r:ℂ)*diffMode x y‖ * ‖1-(r:ℂ)*sumMode e x y‖ := by
    unfold m
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),wall_dist]
    apply max_le
    · have t := sub_nonneg.mpr q.le
      exact ((mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith : r^2 ≤ 1)).trans hn).trans
        (by rw [sq]; exact mul_le_mul c.2.1 d.2.1 t (norm_nonneg _))
    rw [sq,mul_mul_mul_comm]
    exact mul_le_mul c.1 d.1 (by positivity) (norm_nonneg _)
  have t := Real.log_le_log (mul_pos (pow_pos p 2) g) j
  rw [Real.log_mul (pow_pos p 2).ne' g.ne',Real.log_pow,
    Real.log_mul (smoothed_pos a p.le q).ne' (smoothed_pos b p.le q).ne'] at t
  push_cast at t
  change -log _ - log _ ≤ -log m - _
  linarith

theorem wall_lower (l : 0 ≤ e) (u : e ≤ 1) (p : 0 ≤ r) (q : r < 1)
    (n : ℕ) (x y : Angle) :
    cap n (Oval.outer e x) (Oval.outer e y) ≤ wall e r x y + 4*(1-r)/exp (-(n:ℝ)) := by
  have a := (d_unit x y).le
  have b := s_small l u x y
  have c := factor_scale a p q
  have d := factor_scale b p q
  let m := max (exp (-(n:ℝ))) ‖Oval.outer e x-Oval.outer e y‖
  have z : exp (-(n:ℝ)) ≤ m := le_max_left ..
  have g : 0 < m := (Real.exp_pos _).trans_le z
  let v := ‖1-(r:ℂ)*diffMode x y‖ * ‖1-(r:ℂ)*sumMode e x y‖
  have f : 0 < v := mul_pos (smoothed_pos a p q) (smoothed_pos b p q)
  have m' : ‖1-diffMode x y‖ * ‖1-sumMode e x y‖ ≤ m := by
    rw [← wall_dist]; exact le_max_right ..
  have h : v ≤ m+4*(1-r) := by
    have j : ‖1-diffMode x y‖ ≤ 2 := by
      simpa [d_unit,one_add_one_eq_two] using norm_sub_le (1:ℂ) (diffMode x y)
    unfold v
    linarith [mul_le_mul_of_nonneg_right c.2.2.1 (norm_nonneg (1-(r:ℂ)*sumMode e x y)),
      mul_le_mul_of_nonneg_left d.2.2.1 (norm_nonneg (1-diffMode x y)),
      mul_le_mul_of_nonneg_left d.2.2.2 (sub_nonneg.mpr q.le),
      mul_le_mul_of_nonneg_left j (sub_nonneg.mpr q.le)]
  have t := Real.log_le_sub_one_of_pos (div_pos f g)
  rw [Real.log_div f.ne' g.ne'] at t
  have k : v/m-1 ≤ 4*(1-r)/exp (-(n:ℝ)) := by
    rw [show v/m-1=(v-m)/m by rw [sub_div,div_self g.ne']]
    exact (div_le_div_of_nonneg_right (by linarith : v-m ≤ 4*(1-r)) g.le).trans
      (div_le_div_of_nonneg_left (by linarith) (Real.exp_pos _) z)
  have eq : wall e r x y = -log v := by
    unfold wall v
    rw [Real.log_mul (smoothed_pos a p q).ne' (smoothed_pos b p q).ne']
    ring
  rw [eq]
  change -log m ≤ _
  linarith

#print axioms wall_upper
#print axioms wall_lower
end
end Passive.Ellipse
