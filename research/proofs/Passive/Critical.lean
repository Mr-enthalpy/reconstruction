import Passive.Support

/-! At the first exact positive-support threshold, the affine correction
is bounded by a measured zeroth jump and a second test. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Real
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w z x : ι → ℝ} {p y u : κ → ℝ}
  {n : ℕ} {M N : Table} {e : ℝ} {l : List ℝ}

theorem adjusted_atom {s a : ℝ} (hs : |s| ≤ 1/2) (ha : 0 ≤ a ∧ a ≤ 1/4) (c r : ℝ) :
    3/4*r^2 ≤ (1-s^2)*(r^2-c*a*r) + 2*|c| * (phi a * |r|) := by
  have d := gap hs
  have q : (1-s^2)*a ≤ 2*phi a := by
    unfold phi
    nlinarith [ha.1,ha.2,mul_le_mul_of_nonneg_right d.2 ha.1]
  have k : c*r ≤ |c| * |r| := by rw [← abs_mul]; exact le_abs_self _
  have t := mul_le_mul_of_nonneg_left k (mul_nonneg (by linarith [d.1] : 0 ≤ 1-s^2) ha.1)
  linarith only [t,mul_le_mul_of_nonneg_right q (mul_nonneg (abs_nonneg c) (abs_nonneg r)),
    mul_le_mul_of_nonneg_right d.1 (sq_nonneg r)]

theorem Ensemble.critical (h : Ensemble n M w z x) (s : safe l)
    (a : 1 ≤ l.length) (b : 2*l.length+4 ≤ n) :
    3/4 * loss w x l ≤ balance l l M +
      2*|ratio l l| * √(jump M 0 0 * test (l++l) 0 M) := by
  let t := fun i => w i * phi (x i)
  have pos : ∀ i, 0 ≤ t i := fun i => mul_nonneg (h.weight _) (phi_bound (h.power _)).1
  have j : jump M 0 0 = ∑ i, t i := by
    rw [h.j (by omega)]
    simp [t,Boundary.p]
  have cs : ∑ i, t i * |roots l (x i)| ≤ √(jump M 0 0 * test (l++l) 0 M) := by
    have u := sum_mul_sq_le_sq_mul_sq univ (fun i => √(t i))
      (fun i => √(t i)* |roots l (x i)|)
    simp only [← mul_assoc,← pow_two,mul_pow,sq_sqrt (pos _),sq_abs] at u
    rw [j,h.test_sq _ b]
    exact Real.le_sqrt_of_sq_le u
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cs (by positivity)))
  rw [h.balance_eq _ _ s b (by omega),loss,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold t
  linarith only [mul_le_mul_of_nonneg_left (adjusted_atom (h.support i) (h.power i)
    (ratio l l) (roots l (x i))) (h.weight i)]

theorem Ensemble.critical_exact (h : Ensemble n M w z x) (s : safe l)
    (a : 1 ≤ l.length) (b : 2*l.length+4 ≤ n) :
    (balance l l M = 0 ∧ test (l++l) 0 M = 0) ↔ supported w x l := by
  constructor
  · rintro ⟨f,g⟩
    have t := h.critical s a b
    rw [f,g,mul_zero,sqrt_zero,mul_zero,add_zero] at t
    exact h.loss_zero.mp (by linarith)
  · intro t
    exact ⟨h.balance_zero s b (by omega) t (fun _ i => i),
      h.test_zero b (fun i hi => List.mem_cons_of_mem _ (t i hi))⟩

theorem critical_near (h : Ensemble n M w z x) (g : Ensemble n N p y u)
    (s : safe l) (a : 1 ≤ l.length) (b : 2*l.length+4 ≤ n)
    (f : supported p u l) (c : Close n M N e) :
    3/4 * loss w x l ≤ budget l l * e +
      2*|ratio l l| * √(jump M 0 0 * (cost (l++l) * e)) := by
  obtain ⟨t,r⟩ := (g.critical_exact s a b).mpr f
  have v := c.balance_err l l b (by omega)
  have d := (c.factor_err (l++l) (i := 0) (by simp;omega)).1
  rw [t,sub_zero] at v
  rw [r,sub_zero] at d
  have j : 0 ≤ jump M 0 0 := by
    rw [h.j (by omega)]
    simp only [pow_zero,one_mul,Boundary.p,mul_one]
    exact sum_nonneg fun i _ => mul_nonneg (h.weight _) (phi_bound (h.power _)).1
  have k := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans d) j)
  exact (h.critical s a b).trans (add_le_add ((le_abs_self _).trans v)
    (mul_le_mul_of_nonneg_left k (by positivity)))

#print axioms Ensemble.critical
#print axioms Ensemble.critical_exact
#print axioms critical_near
end
end Passive.MomentSplit
