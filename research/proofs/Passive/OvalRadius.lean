import Passive.OvalTrial

namespace Passive.Ellipse
noncomputable section
open Real Set
variable {a x y b : ℝ}

def radius (a b : ℝ) := (b-a)/(1-a*b)

theorem sep (_p : 0 ≤ x) (q : x ≤ 1/2) (u : 0 ≤ y) (v : y ≤ 1/2) :
    0 < 1-x*y := by
  linarith [mul_le_mul q v u (by norm_num)]

theorem radius_range (lo : 0 ≤ a) (h : a ≤ b) (hi : b ≤ 1/2) :
    0 ≤ radius a b ∧ radius a b ≤ b := by
  have e := sep lo (h.trans hi) (lo.trans h) hi
  have b0 := lo.trans h
  rw [radius,div_le_iff₀ e]
  exact ⟨div_nonneg (sub_nonneg.mpr h) e.le, by
    nlinarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 1 by nlinarith) lo]⟩

theorem radius_pos (lo : 0 ≤ a) (h : a < b) (hi : b ≤ 1/2) :
    0 < radius a b := div_pos (sub_pos.mpr h) (sep lo (h.le.trans hi) (lo.trans h.le) hi)

theorem radius_diff (lo : 0 ≤ a) (l : a ≤ x) (hx : x ≤ 1/2) (m : a ≤ y) (hy : y ≤ 1/2) :
    radius a x-radius a y = (x-y)*(1-a^2)/((1-a*x)*(1-a*y)) ∧
    1-radius a x*radius a y = (1-x*y)*(1-a^2)/((1-a*x)*(1-a*y)) := by
  have p := sep lo (l.trans hx) (lo.trans l) hx
  have q := sep lo (m.trans hy) (lo.trans m) hy
  unfold radius
  have f : 0 < 1-x*a := by rwa [mul_comm x]
  have g : 0 < 1-y*a := by rwa [mul_comm y]
  constructor <;> field_simp [p.ne',q.ne',f.ne',g.ne'] <;> ring

theorem radius_isometry (lo : 0 ≤ a) (l : a ≤ x) (hx : x ≤ 1/2)
    (m : a ≤ y) (hy : y ≤ 1/2) :
    |radius a x-radius a y|/(1-radius a x*radius a y) = |x-y|/(1-x*y) := by
  have p := sep lo (l.trans hx) (lo.trans l) hx
  have q := sep lo (m.trans hy) (lo.trans m) hy
  have u := sep (lo.trans l) hx (lo.trans m) hy
  have v : 0 < 1-a^2 := by nlinarith
  obtain ⟨r,s⟩ := radius_diff lo l hx m hy
  rw [r,s,abs_div,abs_mul,abs_of_pos v,abs_of_pos (mul_pos p q)]
  rw [div_div_div_cancel_right₀ (mul_pos p q).ne',mul_div_mul_right _ _ v.ne']

theorem disk_cut (n : ℕ) (u : 0 < 1-x*y) :
    cut n (disk x y) x y = -log (max (exp (-(n:ℝ))) (|x-y|/(1-x*y))) := by
  rw [cut,disk,exp_neg (log _),exp_log u,div_eq_mul_inv]

theorem disk_move (lo : 0 ≤ a) (l : a ≤ x) (hx : x ≤ 1/2)
    (m : a ≤ y) (hy : y ≤ 1/2) (n : ℕ) :
    cut n (disk (radius a x) (radius a y)) (radius a x) (radius a y) =
      cut n (disk x y) x y := by
  obtain ⟨p,q⟩ := radius_range lo l hx
  obtain ⟨r,s⟩ := radius_range lo m hy
  rw [disk_cut n (sep p (q.trans hx) r (s.trans hy)),disk_cut n (sep (lo.trans l) hx
    (lo.trans m) hy),radius_isometry lo l hx m hy]

#print axioms radius_isometry
#print axioms disk_move
end
end Passive.Ellipse
