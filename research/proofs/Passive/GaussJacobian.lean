import Passive.GaussPeriod
import Passive.GaussMap

namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b x : ℝ}

theorem transform (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    |(x^2+a*b)/(2*x^2)| * weight ((a+b)/2) (√(a*b)) (gauss (a*b) x) =
      2 * weight a b x := by
  have u : gauss (a*b) x ^ 2 + ((a+b)/2)^2 =
      ((x^2+a^2)*(x^2+b^2))/(4*x^2) := by
    unfold gauss; field_simp; ring
  have v : gauss (a*b) x ^ 2 + (√(a*b))^2 = (x^2+a*b)^2/(4*x^2) := by
    rw [sq_sqrt (by positivity)]
    unfold gauss; field_simp; ring
  rw [abs_of_pos (by positivity : 0 < (x^2+a*b)/(2*x^2)),weight,weight,u,v,
    div_mul_div_comm,← sq (4*x^2),sqrt_div (by positivity),sqrt_sq (by positivity),
    sqrt_mul (by positivity),sqrt_sq (by positivity)]
  field_simp
  ring

#print axioms transform
end
end Passive.Period
