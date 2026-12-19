import Passive.DiskInverse

namespace Passive.Long
noncomputable section
open Ellipse.Rim Real Period
variable {a b c d : ℝ}

private theorem transform_ratio {k : ℝ} (p : 0 < k) (h : k < 1) :
    π*Period.K (cross k)/Period.K (√(1-cross k^2)) = 2*(π*Period.K k/Period.K (√(1-k^2))) := by
  have d := dual p
  have r := (comp_bounds p h).1
  have t : 0 ≤ 1-k^2 := by nlinarith
  have e : √(1-k^2)^2 + k^2 = 1 := by rw [sq_sqrt t]; ring
  rw [show 1-cross k^2 = Period.comp k^2 by linarith,sqrt_sq r.le,
    K_eq d,K_eq (show Period.comp k^2+cross k^2 = 1 by linarith),
    K_eq (show k^2+√(1-k^2)^2 = 1 by linarith),K_eq e,complement p h,quad p]
  have v : 0 < 1+k := by positivity
  have w := P_positive zero_lt_one (cross_bounds p h).1
  field_simp

set_option maxHeartbeats 600000 in
theorem dual_step (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (j : cayley c = √(cayley b*cayley a)) (q : cayley d = (cayley b+cayley a)/2) :
    onset c d = onset a b ∧ limitValue c d = 2*limitValue a b := by
  have r : Box a := ⟨l,by linarith⟩
  have s : Box b := ⟨l.trans h.le,by linarith⟩
  have p := zero_lt_one.trans_le (cayley_one r)
  have v := zero_lt_one.trans_le (cayley_one s)
  have k := div_pos p v
  have t := (div_lt_one v).mpr (lt_of_not_ge fun g => h.not_ge ((cayley_le s r).mp g))
  have e : cayley c/cayley d = cross (cayley a/cayley b) := by
    rw [j,q,cross]
    have g : √(cayley b*cayley a) = cayley b*√(cayley a/cayley b) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,sq_sqrt k.le,sq_sqrt (by positivity)]
      field_simp
    rw [g]
    field_simp
  refine ⟨?_,by rw [limitValue,e,limitValue]; exact transform_ratio k t⟩
  have m := dual k
  have w := (comp_bounds k t).1
  have f : 0 ≤ 1-(cayley a/cayley b)^2 := by nlinarith
  rw [onset,onset,e,show 1-cross (cayley a/cayley b)^2 =
    Period.comp (cayley a/cayley b)^2 by linarith,sqrt_sq w.le,
    K_eq (show Period.comp (cayley a/cayley b)^2 + cross (cayley a/cayley b)^2 = 1 by linarith),
    K_eq (show √(1-(cayley a/cayley b)^2)^2 + (cayley a/cayley b)^2 = 1 by rw [sq_sqrt f]; ring),
    quad k,q]
  have z := P_positive zero_lt_one (cross_bounds k t).1
  field_simp

#print axioms dual_step
end
end Passive.Long
