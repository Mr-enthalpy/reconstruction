import Passive.GaussMean

namespace Passive.Period
noncomputable section
open Real
variable {r : ℝ}

def comp (r : ℝ) := (1-r)/(1+r)
def cross (r : ℝ) := 2*√r/(1+r)
def ratio (r : ℝ) := π*P 1 (cross r)/P 1 (comp r)

theorem comp_bounds (p : 0 < r) (q : r < 1) :
    0 < comp r ∧ comp r < 1 := by
  unfold comp
  exact ⟨div_pos (sub_pos.mpr q) (by positivity),
    (div_lt_one (by positivity : 0 < 1+r)).mpr (by linarith)⟩

theorem dual (p : 0 < r) : cross r ^ 2 + comp r ^ 2 = 1 := by
  unfold cross comp
  rw [div_pow,mul_pow,sq_sqrt p.le]
  field_simp
  ring

theorem cross_bounds (p : 0 < r) (q : r < 1) : 0 < cross r ∧ cross r < 1 :=
  ⟨by unfold cross; positivity,by nlinarith [dual p,pow_pos (comp_bounds p q).1 2]⟩

theorem quad (p : 0 < r) : P 1 r = (2/(1+r))*P 1 (cross r) := by
  have h := mean zero_lt_one p
  have u := P_scale (show 0 < (1+r)/2 by positivity) 1 (cross r)
  rw [mul_one,show (1+r)/2*cross r = √r by unfold cross; field_simp] at u
  rw [one_mul] at h
  rw [← h,u,inv_div]

theorem complement (p : 0 < r) (q : r < 1) :
    P 1 (comp r) = (1+r)*P 1 (√(1-r^2)) := by
  have h := mean zero_lt_one (comp_bounds p q).1
  have u := P_scale (show 0 < (1+r)⁻¹ by positivity) 1 (√(1-r^2))
  have j : (1+r)⁻¹*√(1-r^2) = √(comp r) := by
    have a := (comp_bounds p q).1
    have b : 0 < 1-r^2 := by nlinarith
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt b.le,sq_sqrt a.le,comp]
    field_simp
    ring
  rw [mul_one,j,inv_inv] at u
  rw [one_mul,show (1+comp r)/2 = (1+r)⁻¹ by unfold comp; field_simp; ring] at h
  exact h.symm.trans u

#print axioms quad
#print axioms complement
end
end Passive.Period
