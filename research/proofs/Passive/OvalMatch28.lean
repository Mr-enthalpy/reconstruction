import Passive.OvalSym

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
variable {e l x y : ℝ}

theorem close (p : e ∈ Icc (0:ℝ) (1/64)) (g : Gain l) (a : Site x) :
    |image e l x - step e l x| ≤ 48*e^2 := by
  have h : Small e := by rw [Small,abs_of_nonneg p.1]; exact p.2
  obtain ⟨d,r,j⟩ := image_exp p.1 p.2 g.1 g.2 a.1 a.2
  have v : |image e l x - (x+e*speed l x)| ≤ e^2*46 := by
    rw [r,show x+e*speed l x+e^2*W l x+e^3*d-(x+e*speed l x) =
      e^2*(W l x+e*d) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
    linarith [horner p.1 (by linarith [p.2]) (W l x) d,abs_nonneg x,abs_nonneg (speed l x)]
  have b : speed l x = first l x*(1-x^2) :=
    (div_mul_cancel₀ _ (by nlinarith [a.1,a.2] : 1-x^2 ≠ 0)).symm
  have q : 0 < 1+x*(e*first l x) := by linarith [denom h g a]
  have k : |speed l x| ≤ 1 := by
    rw [b,abs_mul,abs_of_pos (by nlinarith [a.1,a.2] : 0 < 1-x^2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)).trans (unit g a)
  have w : |x+e*speed l x-step e l x| ≤ 2*e^2 := by
    rw [step,sub_div' q.ne']
    have eq : (x+e*speed l x)*(1+x*(e*first l x))-(x+e*first l x) =
        e^2*(x*speed l x*first l x) := by rw [b]; ring
    rw [eq,abs_div,abs_of_pos q,div_le_iff₀ q,abs_mul,abs_of_nonneg (sq_nonneg _),
      abs_mul,abs_mul,abs_of_nonneg a.1]
    have u := mul_le_one₀ (mul_le_one₀ (by linarith [a.2] : x ≤ 1)
      (abs_nonneg _) k) (abs_nonneg _) (unit g a)
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg e),
      mul_le_mul_of_nonneg_left (denom h g a) (sq_nonneg e)]
  linarith [abs_sub_le (image e l x) (x+e*speed l x) (step e l x)]

theorem spread (p : Small e) (g : Gain l) (a : Site x) (b : Site y) (lt : x < y) :
    (y-x)/8 ≤ step e l y-step e l x := by
  have r (t : ℝ) (u : Site t) : 1+t*(e*first l t) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (bound p g u)).2 u.1,u.1,u.2]
  have j : den e l x y ≤ 2*2 := mul_le_mul (r _ a) (r _ b)
    (by linarith [denom p g b]) (by norm_num)
  rw [(identities p g a b).1,le_div_iff₀ (den_pos p g a b)]
  linarith [mul_le_mul_of_nonneg_left j (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left (log_factor p g a b (bounds g a b).1).1 (sub_nonneg.mpr lt.le)]

#print axioms close
#print axioms spread
end
end Passive.Ellipse.Flow
