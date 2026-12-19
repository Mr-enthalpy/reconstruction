import Passive.GaussEven

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b x : ℝ}

def root (a x : ℝ) := √(x^2+a^2)
def rational (b x : ℝ) := (x+1)⁻¹*(x+b)⁻¹

theorem root_spec (ha : 0 < a) (hx : 0 ≤ x) :
    0 < root a x ∧ x ≤ root a x ∧ a ≤ root a x ∧ root a x ≤ x+a ∧
    root a x ^ 2 = x^2+a^2 := by
  unfold root
  have r := sq_sqrt (show 0 ≤ x^2+a^2 by positivity)
  exact ⟨by positivity,le_sqrt_of_sq_le (by nlinarith),
    le_sqrt_of_sq_le (by nlinarith),sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩,r⟩

theorem error (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ (root a x)⁻¹ - (x+a)⁻¹ ∧
    (root a x)⁻¹ - (x+a)⁻¹ ≤ x*(x^2+a^2)⁻¹ ∧
    (root a x)⁻¹ - (x+a)⁻¹ ≤ a*(x^2+a^2)⁻¹ := by
  obtain ⟨p,q,r,s,t⟩ := root_spec ha hx
  have h : (root a x)⁻¹ - (x+a)⁻¹ ≤ (x+a-root a x)*(x^2+a^2)⁻¹ := by
    rw [← t,← div_eq_mul_inv,← one_div,← one_div,div_sub_div _ _ p.ne' (by positivity),one_mul,mul_one]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left s p.le)
  exact ⟨sub_nonneg.mpr (inv_anti₀ p s),
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

theorem compare (hb : 0 < b) (hx : 0 ≤ x) :
    rational b x ≤ weight 1 b x ∧
    weight 1 b x ≤ rational b x + weight 1 1 x + b*weight b b x := by
  obtain ⟨p,q,_,_,_⟩ := root_spec hb hx
  obtain ⟨k,l,_⟩ := error zero_lt_one hx
  obtain ⟨g,_,j⟩ := error hb hx
  have s := mul_le_mul_of_nonneg_right l (inv_pos.mpr p).le
  have t := mul_le_mul_of_nonneg_right j (show 0 ≤ (x+1)⁻¹ by positivity)
  have m : x*(x^2+1^2)⁻¹*(root b x)⁻¹ ≤ (x^2+1^2)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ p,mul_comm x]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have n := mul_le_of_le_one_right (show 0 ≤ b*(x^2+b^2)⁻¹ by positivity)
    (show (x+1)⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ (by linarith))
  rw [weight,sqrt_mul (by positivity),mul_inv,rational,weight,← sq,sqrt_sq (by positivity),
    weight,← sq (x^2+b^2),sqrt_sq (by positivity)]
  unfold root at *
  exact ⟨mul_le_mul (sub_nonneg.mp k) (sub_nonneg.mp g) (by positivity)
    (by positivity),by linarith⟩

#print axioms compare
end
end Passive.Period
