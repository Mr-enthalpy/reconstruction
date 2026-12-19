import Passive.OvalFlow

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
variable {e l x y : ℝ}

def A (x y : ℝ) := x*y+(x^2+y^2)/(1-x*y)
def B (x y : ℝ) := (1+x*y)/(1-x*y)
def score (l x y : ℝ) := A x y - l * B x y
def D (l x y : ℝ) := (l*(1+x*y)-(x^2+x*y+y^2-x^2*y^2))/((1-x^2)*(1-y^2))
def H (l x y : ℝ) := (1-x*y)*D l x y
def J (l x y : ℝ) := (y-x)^2*D l x y/(1-x*y)

theorem coeff (a : Site x) (b : Site y) (l : ℝ) :
    first l y - first l x = (y-x)*D l x y ∧ J l x y - H l x y = score l x y := by
  have u : 0 < 1-x^2 := by nlinarith [a.1,a.2]
  have v : 0 < 1-y^2 := by nlinarith [b.1,b.2]
  have w : 0 < 1-x*y := by nlinarith [a.1,a.2,b.1,b.2]
  have t : 0 < 1-y*x := by rwa [mul_comm y]
  unfold first J H D score A B
  constructor <;> field_simp [w.ne',t.ne'] <;> ring

theorem bounds (p : Gain l) (a : Site x) (b : Site y) :
    |H l x y| ≤ 4 ∧ |J l x y| ≤ 4 := by
  have u : 3/4 ≤ 1-x^2 := by nlinarith [a.1,a.2]
  have v : 3/4 ≤ 1-y^2 := by nlinarith [b.1,b.2]
  have w : 3/4 ≤ 1-x*y := by nlinarith [a.1,a.2,b.1,b.2]
  have m : 0 ≤ x*y := mul_nonneg a.1 b.1
  have g : 0 ≤ l*(1+x*y) := mul_nonneg p.1 (by linarith)
  have k := mul_le_of_le_one_left (show 0 ≤ 1+x*y by linarith) p.2
  have c := mul_le_mul u v (by norm_num) (by linarith)
  have j : |D l x y| ≤ 4 := by
    have f : x^2*y^2 ≤ x^2 := mul_le_of_le_one_right (sq_nonneg x) (by linarith)
    have d : 0 < (1-x^2)*(1-y^2) := by linarith
    rw [D,abs_div,abs_of_pos d,div_le_iff₀ d,abs_le]
    constructor <;> linarith [sq_nonneg x,sq_nonneg y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have r : (y-x)^2 ≤ 1-x*y := by nlinarith [a.1,b.1,a.2,b.2]
  have d : 0 < 1-x*y := by linarith
  rw [H,J,abs_div,abs_mul,abs_mul,abs_of_pos d,abs_of_nonneg (sq_nonneg (y-x)),div_le_iff₀ d]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans j,
    (mul_le_mul r j (abs_nonneg _) d.le).trans_eq (mul_comm ..)⟩

#print axioms coeff
#print axioms bounds
end
end Passive.Ellipse.Flow
