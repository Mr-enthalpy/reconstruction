import Passive.DiskEquation2
namespace Passive.Period
noncomputable section
open Real MeasureTheory Set
variable {a b : ℝ}
def agm (a b : ℝ) := π/(2*P a b)

theorem agm_step (p : 0 < b) (h : b ≤ a) :
    agm a b = agm ((a+b)/2) (√(a*b)) ∧
    √(a*b) ≤ (a+b)/2 ∧
    8*b*((a+b)/2-√(a*b)) ≤ (a-b)^2 := by
  have q := p.trans_le h
  have m := Real.sq_sqrt (mul_nonneg q.le p.le)
  have l : b ≤ √(a*b) := by
    exact (le_sqrt p.le (by positivity)).mpr (by nlinarith)
  have u : √(a*b) ≤ (a+b)/2 :=
    sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (a-b)]⟩
  refine ⟨by rw [agm,agm,mean q p],u,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ (a+b)/2+√(a*b)-2*b by linarith)]

theorem agm_box (p : 0 < b) (h : b ≤ a) : b ≤ agm a b ∧ agm a b ≤ a := by
  have q := p.trans_le h
  have d := div_le_one q |>.mpr h
  obtain ⟨l,u⟩ := P_bounds (div_pos p q) d
  have e := P_scale q 1 (b/a)
  rw [mul_one,mul_div_cancel₀ _ q.ne'] at e
  have j : 0 < P 1 (b/a) := by linarith [pi_pos]
  rw [agm,e,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  rw [inv_div] at u
  constructor
  · field_simp at u ⊢
    linarith
  · field_simp
    linarith

#print axioms agm_step
#print axioms agm_box
end
end Passive.Period

namespace Passive.Long
noncomputable section
open Real Ellipse.Rim
theorem onset_agm {a b : ℝ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    onset a b = Period.agm (cayley b) (cayley a) := by
  have u : Box a := ⟨lo,by linarith⟩
  have v : Box b := ⟨lo.trans ab.le,by linarith⟩
  have p := zero_lt_one.trans_le (cayley_one u)
  have q := zero_lt_one.trans_le (cayley_one v)
  have h := (div_le_one q).mpr ((cayley_le u v).mpr ab.le)
  have d : 0 ≤ 1-(cayley a/cayley b)^2 := by nlinarith [div_pos p q]
  have e := Period.P_scale q 1 (cayley a/cayley b)
  rw [mul_one,mul_div_cancel₀ _ q.ne'] at e
  rw [onset,Period.agm,e,Period.K_eq (show √(1-(cayley a/cayley b)^2)^2+
    (cayley a/cayley b)^2 = 1 by rw [sq_sqrt d]; ring)]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring
#print axioms onset_agm
end
end Passive.Long
