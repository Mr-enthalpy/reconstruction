import Passive.OvalOrder

namespace Passive.Ellipse.Rim
noncomputable section
open Real

theorem endpoint_modulus (I J : Rim) :
    |I.R-J.R| ≤ 4*(|I.a-J.a|+|I.b-J.b|) := by
  have d (L : Rim) : 1/2 ≤ 1-L.a*L.b := by
    linarith [mul_le_mul (L.ab.le.trans L.hi) L.hi (L.lo.trans L.ab.le) (by norm_num)]
  have r (L : Rim) : L.R*(1-L.a*L.b) = L.b-L.a :=
    div_mul_cancel₀ _ (by linarith [d L])
  have u {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) : |1-J.R*t| ≤ 1 := by
    rw [abs_of_pos (sep J.pos.le J.half a b)]
    exact sub_le_self _ (mul_nonneg J.pos.le a)
  have v : |1+J.R*I.a| ≤ 2 := by
    rw [abs_of_pos (by linarith [mul_nonneg J.pos.le I.lo] : 0 < 1+J.R*I.a)]
    linarith [sep J.pos.le J.half I.lo (I.ab.le.trans I.hi)]
  have f : (I.R-J.R)*(1-I.a*I.b) =
      (I.b-J.b)*(1+J.R*I.a) - (I.a-J.a)*(1-J.R*J.b) := by
    linarith [r I,r J]
  have k := abs_sub ((I.b-J.b)*(1+J.R*I.a)) ((I.a-J.a)*(1-J.R*J.b))
  rw [← f,abs_mul,abs_mul,abs_mul,abs_of_pos (by linarith [d I] : 0 < 1-I.a*I.b)] at k
  linarith [mul_le_mul_of_nonneg_left (d I) (abs_nonneg (I.R-J.R)),
    mul_le_mul_of_nonneg_left v (abs_nonneg (I.b-J.b)),abs_nonneg (I.a-J.a),
    mul_le_of_le_one_right (abs_nonneg (I.a-J.a)) (u (J.lo.trans J.ab.le) J.hi)]

#print axioms endpoint_modulus
end
end Passive.Ellipse.Rim
