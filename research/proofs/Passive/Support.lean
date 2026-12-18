import Passive.Balance

/-! Linear bounds for candidate support tests and an endpoint shortcut. -/
namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w z x : ι → ℝ} {p y u : κ → ℝ}
  {n : ℕ} {M N : Table} {e : ℝ} {l : List ℝ}

theorem Ensemble.loss_zero (h : Ensemble n M w z x) :
    loss w x l ≤ 0 ↔ supported w x l := by
  constructor
  · intro b i hi
    have s := single_le_sum (f := fun j => w j * roots l (x j)^2)
      (fun j _ => mul_nonneg (h.weight _) (sq_nonneg _)) (mem_univ i)
    apply (roots_zero _ _).mp
    by_contra q
    exact (mul_pos hi (sq_pos_of_ne_zero q)).not_ge (s.trans b)
  · intro a
    apply le_of_eq
    apply sum_eq_zero
    intro i _
    rcases (h.weight i).eq_or_lt with f|f
    · simp [← f]
    · simp [(roots_zero _ _).mpr (a i f)]

theorem Ensemble.linear (h : Ensemble n M w z x) (s : safe l)
    (b : 2*l.length+5 ≤ n) :
    9/16 * loss w x l ≤ balance l (l++l) M ∧ balance l (l++l) M ≤ loss w x l := by
  rw [h.balance_eq _ _ s.double (by omega) (by simp;omega),loss,mul_sum]
  have per (i : ι) :
      9/16 ≤ (1-(z i)^2)*(1-ratio l (l++l)*x i) ∧
      (1-(z i)^2)*(1-ratio l (l++l)*x i) ≤ 1 := by
    have r := s.ratio_bounds
    have a := h.power i
    have z0 := gap (h.support i)
    have q : 3/4 ≤ 1-ratio l (l++l)*x i := by
      linarith [a.2,mul_le_of_le_one_left a.1 r.2]
    constructor
    · linarith [mul_le_mul z0.1 q (by norm_num) (by linarith [z0.1])]
    · exact (mul_le_of_le_one_right (by linarith [z0.1])
        (by linarith [mul_nonneg r.1 a.1])).trans z0.2
  constructor <;> apply sum_le_sum <;> intro i _ <;> rw [roots_append]
  · linarith only [mul_le_mul_of_nonneg_right (per i).1
      (mul_nonneg (h.weight i) (sq_nonneg (roots l (x i))))]
  · linarith only [mul_le_mul_of_nonneg_right (per i).2
      (mul_nonneg (h.weight i) (sq_nonneg (roots l (x i))))]

theorem linear_near (h : Ensemble n M w z x) (g : Ensemble n N p y u)
    (s : safe l) (b : 2*l.length+5 ≤ n) (a : supported p u l) (c : Close n M N e) :
    9/16 * loss w x l ≤ budget l (l++l) * e := by
  have t := c.balance_err l (l++l) (by omega) (by simp;omega)
  rw [g.balance_zero s.double (by omega) (by simp;omega) a (by simp),sub_zero] at t
  exact (h.linear s b).1.trans ((le_abs_self _).trans t)

theorem Ensemble.endpoint (h : Ensemble n M w z x) (b : 2*l.length+4 ≤ n) :
    loss w x (0::l) ≤ test (l++l) 0 M := by
  rw [loss,h.test_sq _ b]
  apply sum_le_sum
  intro i _
  have a := h.power i
  have t : (x i)^2 ≤ phi (x i) := by unfold phi; nlinarith [a.1,a.2]
  rw [roots,sub_zero,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (h.weight i)) (sq_nonneg _)

theorem Ensemble.test_zero (g : Ensemble n N p y u) (b : 2*l.length+4 ≤ n)
    (a : supported p u (0::l)) : test (l++l) 0 N = 0 := by
  rw [g.test_sq _ b]
  apply sum_eq_zero
  intro i _
  rcases (g.weight i).eq_or_lt with f|f
  · simp [← f]
  rcases List.mem_cons.mp (a i f) with r|r
  · simp [phi,r]
  · simp [(roots_zero _ _).mpr r]

theorem endpoint_near (h : Ensemble n M w z x) (g : Ensemble n N p y u)
    (b : 2*l.length+4 ≤ n) (a : supported p u (0::l)) (c : Close n M N e) :
    loss w x (0::l) ≤ cost (l++l) * e := by
  have t := (c.factor_err (l++l) (i := 0) (by simp;omega)).1
  rw [g.test_zero b a,sub_zero] at t
  exact (h.endpoint b).trans ((le_abs_self _).trans t)

#print axioms Ensemble.loss_zero
#print axioms Ensemble.linear
#print axioms linear_near
#print axioms endpoint_near
end
end Passive.MomentSplit
