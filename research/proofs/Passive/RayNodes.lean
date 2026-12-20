import Passive.RaySplit

namespace Passive.Ray
noncomputable section
open Real Period Finset Filter
variable {k : ℕ} {r s : ℝ}

def budget (k : ℕ) (r : ℝ) := ((k:ℝ)+1) * exp (-(k:ℝ)*ratio r)

theorem log_bound (d : ℕ) (p : 0 < r) (q : r < 1) :
    ratio r + log r ≤ 2*log 2 + (2+2*π)/2^d := by
  induction d generalizing r with
  | zero =>
    rw [pow_zero,div_one]
    linarith [(ratio_log p q).2,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  | succ d ih =>
    obtain ⟨s,h⟩ := step_exists p q
    have a := ih (pow_pos h.a 2) (by nlinarith [h.a,h.b])
    have m := log_le_log p (show r ≤ 2*s by nlinarith [h.eq,mul_nonneg p.le (sq_nonneg s)])
    rw [log_mul (by norm_num) h.a.ne'] at m
    rw [h.double,log_pow] at a
    rw [pow_succ,← div_div]
    norm_num at a
    linarith

theorem mid_cost (p : 0 < r) (q : r < 1) :
    r ≤ 2^2 * exp (-ratio r) := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop
    (2+2*π)
  have u := ge_of_tendsto (tendsto_const_nhds.add t)
    (Filter.Eventually.of_forall fun d => log_bound d p q)
  rw [← log_le_log_iff p (by positivity),log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  norm_num
  linarith

theorem Step.mid_cost (h : Step r s) :
    s ≤ 2 * exp (-ratio r) := by
  have b := Ray.mid_cost (pow_pos h.a 2) (by nlinarith [h.a,h.b])
  rw [h.double,show -(2*ratio r) = -ratio r + -ratio r by ring,exp_add,← sq,← mul_pow] at b
  exact le_of_sq_le_sq b (by positivity)

theorem Step.even (h : Step r s) (k : ℕ) :
    budget k (s^2) ≤ budget (k+k) r := by
  unfold budget
  rw [h.double,Nat.cast_add,show -(k:ℝ)*(2*ratio r) = -((k:ℝ)+k)*ratio r by ring]
  gcongr
  simp

theorem Step.odd (h : Step r s) (k : ℕ) :
    s * budget k (s^2) ≤ budget (k+k+1) r := by
  apply le_trans (mul_le_mul_of_nonneg_right h.mid_cost (by unfold budget;positivity))
  unfold budget
  rw [h.double,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    show (k:ℝ)+k+1+1 = 2*(k+1) by ring,
    show -((k:ℝ)+k+1)*ratio r = -ratio r + -(k:ℝ)*(2*ratio r) by ring,exp_add]
  exact le_of_eq (by ring)

def Good (k : ℕ) (r : ℝ) := ∃ S : Finset ℝ, S.card = k ∧
  (∀ y ∈ S, y ∈ Set.Ioo 0 r) ∧ (∀ x ∈ Set.Icc 0 r, ∏ y ∈ S, rho x y ≤ budget k r)

theorem Step.recur (h : Step r s) (g : Good k (s^2)) : Good (k+k) r ∧ Good (k+k+1) r := by
  obtain ⟨S,c,u,m⟩ := g
  obtain ⟨T,d,n,a,b⟩ := h.split S u
  rw [c] at d
  have y (x : ℝ) (e : x ∈ Set.Icc 0 r) : ∏ z ∈ T, rho x z ≤ budget k (s^2) := by
    rw [b x e]
    exact m _ (h.square e)
  refine ⟨⟨T,d,a,fun x e => (y x e).trans (h.even k)⟩,insert s T,by rw [card_insert_of_notMem n,d],?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with j|j
    · rw [j];exact h.mid
    · exact a z j
  · intro x e
    have t : rho x s ≤ s := abs_le.mpr (h.forward e)
    rw [prod_insert n]
    exact (mul_le_mul t (y x e) (prod_nonneg fun _ _ => rho_nn _ _) h.a.le).trans (h.odd k)

theorem good (k : ℕ) (p : 0 < r) (q : r < 1) : Good k r := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases z : k = 0
    · subst k
      exact ⟨∅,by simp,by simp,by simp [budget]⟩
    obtain ⟨s,h⟩ := step_exists p q
    have b := h.recur (ih (k/2) (by omega) (pow_pos h.a 2) (by nlinarith [h.a,h.b]))
    rcases (show k/2+k/2 = k ∨ k/2+k/2+1 = k by omega) with e|e
    · exact e ▸ b.1
    · exact e ▸ b.2

theorem upper_nodes (k : ℕ) (p : 0 < r) (q : r < 1) :
    ∃ u : Fin k → ℝ, Function.Injective u ∧ (∀ i, u i ∈ Set.Ioo 0 r) ∧
      ∀ x ∈ Set.Icc 0 r, ∏ i, rho x (u i) ≤ ((k:ℝ)+1)*exp (-(k:ℝ)*ratio r) := by
  obtain ⟨S,c,u,m⟩ := good k p q
  let e : ↥S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using c)
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,
    fun i => u _ (e.symm i).property,fun x hx => ?_⟩
  apply le_trans _ (m x hx)
  rw [← prod_coe_sort S (fun j => rho x j)]
  exact le_of_eq (Fintype.prod_equiv e.symm _ _ fun _ => rfl)

theorem dyadic (j : ℕ) (p : 0 < r) (q : r < 1) :
    ∃ S : Finset ℝ, S.card = 2^j ∧ (∀ y ∈ S, y ∈ Set.Ioo 0 r) ∧
      ∀ x ∈ Set.Icc 0 r, ∏ y ∈ S, rho x y ≤ 2 * exp (-(2:ℝ)^j*ratio r) := by
  induction j generalizing r with
  | zero =>
    simpa [Good,budget,one_add_one_eq_two] using good 1 p q
  | succ j ih =>
    obtain ⟨s,h⟩ := step_exists p q
    obtain ⟨S,c,d,f⟩ := ih (pow_pos h.a 2) (by nlinarith [h.a,h.b])
    obtain ⟨T,a,_,b,e⟩ := h.split S d
    refine ⟨T,by rw [a,c,pow_succ,mul_two],b,fun x hx => ?_⟩
    rw [e _ hx]
    have v := f _ (h.square hx)
    rw [h.double] at v
    convert v using 3
    ring

#print axioms dyadic
#print axioms upper_nodes
end
end Passive.Ray
