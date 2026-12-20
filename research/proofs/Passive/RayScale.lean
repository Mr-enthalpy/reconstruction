import Passive.RayNodes

namespace Passive.Ray
noncomputable section
open Real Period Set
variable {x y r t : ℝ} {k : ℕ}

theorem mapped (p : 0 < r) (t0 : 0 < t) (a : x ∈ Icc 0 r) :
    t*x/r ∈ Icc 0 t :=
  ⟨div_nonneg (mul_nonneg t0.le a.1) p.le,(div_le_iff₀ p).mpr (by gcongr;exact a.2)⟩

theorem scale_factor (p : 0 < r) (q : r < 1) (a : x ∈ Icc 0 r) (b : y ∈ Icc 0 r)
    (t0 : 0 < t) (t1 : t < 1) (hn : 0 < k)
    (lim : k*(t-r) ≤ r*(1-t^2)) :
    rho (t*x/r) (t*y/r) ≤ exp (2/k)*rho x y := by
  have u := mapped p t0 a
  have v := mapped p t0 b
  have z := denom_pos t1 u v
  have l := denom_pos q a b
  have kp : 0 < (k:ℝ) := by exact_mod_cast hn
  have e : t/r * (1-y*x) ≤ exp (2/k)*(1-t*y/r*(t*x/r)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) z.le)
    have eq : t/r*(1-y*x) - (1-t*y/r*(t*x/r)) = (t-r)/r*(1+t*y/r*x) := by
      field_simp
      ring
    have m := mul_nonneg v.1 a.1
    have g : t*y/r*x ≤ 1 := (mul_le_mul v.2 a.2 a.1 t0.le).trans (by nlinarith)
    have h : 1-t^2 ≤ 1-t*y/r*(t*x/r) := by
      rw [sq];exact sub_le_sub_left (mul_le_mul v.2 u.2 u.1 t0.le) _
    have s : (t-r)/r ≤ (1-t^2)/k := by
      rw [div_le_div_iff₀ p kp]
      linarith
    have d : 0 < 1-t^2 := by nlinarith
    have f := mul_le_mul s (show 1+t*y/r*x ≤ 2 by linarith)
      (by linarith : 0 ≤ 1+t*y/r*x) (by positivity)
    rw [show (1-t^2)/k*2 = 2/k*(1-t^2) by ring] at f
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/(k:ℝ))]
  rw [rho,rho,abs_div,abs_div,abs_of_pos z,abs_of_pos l,
    show t*x/r-t*y/r = t/r*(x-y) by ring,abs_mul,abs_of_pos (div_pos t0 p),
    ← mul_div_assoc (exp _),div_le_div_iff₀ z l]
  linarith [mul_le_mul_of_nonneg_right e (abs_nonneg (x-y))]

theorem scale_rate (p : 0 < r) (q : r < 1) (t0 : 0 < t) (t1 : t < 1) (hn : 0 < k)
    (lim : k*(t-r) ≤ r*(1-t^2)) :
    exp (-(k:ℝ)*ratio t) ≤ exp 2 * (((k:ℝ)+1) * exp (-(k:ℝ)*ratio r)) := by
  obtain ⟨u,_,h,b⟩ := upper_nodes k p q
  let v (i : Fin k) := t*u i/r
  obtain ⟨y,j,g⟩ := any_nodes t0 t1 (u := v) fun i => mapped p t0 (Ioo_subset_Icc_self (h i))
  let x := r*y/t
  have a : x ∈ Icc 0 r := mapped t0 p j
  have f (i : Fin k) : rho y (v i) ≤ exp (2/k)*rho x (u i) := by
    have e := scale_factor p q a (Ioo_subset_Icc_self (h i)) t0 t1 hn lim
    rw [show t*x/r = y by unfold x;field_simp] at e
    exact e
  apply g.trans
  apply le_trans (Finset.prod_le_prod (fun _ _ => rho_nn _ _) fun i _ => f i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_nat_mul,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (b x a) (exp_pos _).le

#print axioms scale_rate
end
end Passive.Ray
