import Passive.CayleyWarp

namespace Passive.Ellipse.Rim.Warp
noncomputable section
open Real Set
variable {x y e : ℝ}

theorem log_bound (p : Small e) {a b : ℝ} (ha : |a| ≤ 12) (hb : |b| ≤ 12) :
    log (1+e*b)-log (1+e*a) ≤ e*(b-a)+288*e^2 := by
  have k := good p ha
  have m : 0 < 1+e*a := by linarith
  have j := log_le_sub_one_of_pos (inv_pos.mpr m)
  rw [log_inv] at j
  have z : (1+e*a)⁻¹-1 ≤ -e*a+288*e^2 := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ m]
    have t := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at t
    linarith [mul_le_mul_of_nonneg_left t (sq_nonneg e),
      mul_le_mul_of_nonneg_left k (sq_nonneg e)]
  linarith [log_le_sub_one_of_pos (by linarith [good p hb] : 0 < 1+e*b)]

theorem coord (a : Box x) (b : Box y) :
    |x-y| /(1-x*y) = |cayley x-cayley y| /(cayley x+cayley y) := by
  have u : 0 < 1-x := by linarith [a.2]
  have v : 0 < 1-y := by linarith [b.2]
  have m : cayley x-cayley y = (x-y)*(2/((1-x)*(1-y))) := by
    unfold cayley; field_simp; ring
  have l : cayley x+cayley y = (1-x*y)*(2/((1-x)*(1-y))) := by
    unfold cayley; field_simp; ring
  rw [m,l,abs_mul,abs_of_pos (by positivity : 0 < 2/((1-x)*(1-y))),
    mul_div_mul_right _ _ (by positivity : 2/((1-x)*(1-y)) ≠ 0)]

theorem coordinate (a : 0 ≤ x) (b : x ≤ 1/3) : Input (cayley x) :=
  ⟨cayley_one ⟨a,by linarith⟩,by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-x)]; linarith⟩

theorem scaled_cost (p : Small e) {α β : ℝ} (u : |α| ≤ 12) (v : |β| ≤ 12)
    (t : ℝ) (n : ℕ) :
    costD n (t*((1+e*α)/(1+e*β))) ≤ costD (n+1) t + e*(β-α) + 288*e^2 := by
  let A := 1+e*α
  let B := 1+e*β
  have i : 0 < A := by unfold A; linarith [good p u]
  have j : 0 < B := by unfold B; linarith [good p v]
  have k : log B-log A ≤ e*(β-α)+288*e^2 := log_bound p u v
  have m : exp (-((n+1:ℕ):ℝ))*(A/B) ≤ exp (-(n:ℝ)) := by
    have r : A/B ≤ exp 1 := by
      rw [← log_le_iff_le_exp (div_pos i j),log_div i.ne' j.ne']
      have l := mul_le_mul p v (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at l
      have w := mul_le_mul p u (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at w
      have d : A/B ≤ 2 := (div_le_iff₀ j).mpr (by
        unfold A B; linarith [(abs_le.mp l).1,(abs_le.mp w).2])
      rw [← log_div i.ne' j.ne']
      linarith [log_le_sub_one_of_pos (div_pos i j)]
    exact (mul_le_mul_of_nonneg_left r (exp_pos _).le).trans_eq (by
      rw [← exp_add]; push_cast; congr 1; ring)
  have z := div_pos i j
  have g := max_le_max m (le_refl (t*(A/B)))
  rw [← max_mul_of_nonneg _ _ z.le] at g
  have h := (exp_pos _).trans_le (le_max_left (exp (-((n+1:ℕ):ℝ))) t)
  have l := log_le_log (mul_pos h z) g
  rw [log_mul h.ne' z.ne',log_div i.ne' j.ne'] at l
  unfold costD
  linarith

theorem payoff (p : Small e) (a : Input x) (b : Input y) (n : ℕ) :
    costD n (|cubic e x-cubic e y| /(cubic e x+cubic e y)) ≤
    costD (n+1) (|x-y| /(x+y)) + (-2*e)*(x*y) + 288*e^2 := by
  obtain ⟨u,v⟩ := factor_bound a b
  have i : 0 < 1+e*plus x y := by linarith [good p u]
  rw [(diff e x y).1,(diff e x y).2,abs_mul,abs_of_pos i,mul_div_mul_comm]
  rw [show -2*e*(x*y)=e*(minus x y-plus x y) by unfold plus minus; ring]
  exact scaled_cost p u v _ _

#print axioms scaled_cost
#print axioms payoff
end
end Passive.Ellipse.Rim.Warp
