import Passive.AntiDiagonal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial


def poly : List ℝ → ℝ[X]
  | [] => 1
  | v :: l => (X-C v)*poly l

theorem evaluate (l : List ℝ) (u : ℝ) :
    eval u (poly l) = MomentSplit.roots l u := by
  induction l with
  | nil => simp [poly,MomentSplit.roots]
  | cons v l ih => simp [poly,MomentSplit.roots,ih]

theorem nonzero (l : List ℝ) : poly l ≠ 0 := by
  induction l with
  | nil => simp [poly]
  | cons v l ih => exact mul_ne_zero (X_sub_C_ne_zero v) ih

theorem size (l : List ℝ) : (poly l).natDegree = l.length := by
  induction l with
  | nil => simp [poly]
  | cons v l ih =>
    rw [poly,natDegree_mul (X_sub_C_ne_zero _) (nonzero _),natDegree_X_sub_C,ih]
    simp [Nat.add_comm]

variable {l : List ℝ} {f g : ℝ[X]} {v : ℝ}

theorem simple (nd : l.Nodup) (z : ∀ v ∈ l, eval v f = 0) : poly l ∣ f := by
  induction l generalizing f with
  | nil => simp [poly]
  | cons v l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have t : X - C v ∣ f := dvd_iff_isRoot.mpr (z v (by simp))
    obtain ⟨g,rfl⟩ := t
    rw [poly]
    apply mul_dvd_mul_left
    apply ih b
    intro y hy
    have e := z y (by simp [hy])
    rw [eval_mul,eval_sub,eval_X,eval_C] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))

theorem derivative_nonzero (nd : l.Nodup) (m : v ∈ l) :
    eval v (derivative (poly l)) ≠ 0 := by
  induction l with
  | nil => simp at m
  | cons u l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [poly,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,
      eval_sub,eval_X,eval_C,evaluate]
    rcases List.mem_cons.mp m with rfl|m
    · simpa using mt (roots_zero l v).mp a
    · have ne : v ≠ u := by rintro rfl; contradiction
      rw [(roots_zero l v).mpr m,zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr ne) (ih b m)

theorem repeated (nd : l.Nodup) (z : ∀ v ∈ l, eval v f = 0)
    (d : ∀ v ∈ l, eval v (derivative f) = 0) : poly l ^ 2 ∣ f := by
  obtain ⟨g,rfl⟩ := simple nd z
  rw [pow_two]
  apply mul_dvd_mul_left
  apply simple nd
  intro v hv
  have a := d v hv
  rw [derivative_mul,eval_add,eval_mul,eval_mul,evaluate l v,(roots_zero _ _).mpr hv,
    zero_mul,add_zero] at a
  exact (mul_eq_zero.mp a).resolve_left (derivative_nonzero nd hv)

theorem endpoints (s : safe l) (m : 1 ≤ l.length) (p : 0 ∉ l) :
    0 < eval 0 (poly l^2) ∧ eval 0 (poly l^2) < eval 1 (poly l^2) := by
  rw [eval_pow,eval_pow,evaluate,evaluate]
  refine ⟨sq_pos_of_ne_zero (mt (roots_zero l 0).mp p),?_⟩
  cases l with
  | nil => simp at m
  | cons v l =>
    have q := s v (by simp)
    have t : safe l := fun y hy => s y (by simp [hy])
    have a : |MomentSplit.roots (v::l) 0| < MomentSplit.roots (v::l) 1 := by
      rw [MomentSplit.roots,MomentSplit.roots,abs_mul,zero_sub,abs_neg,abs_of_nonneg q.1]
      exact (mul_le_mul_of_nonneg_left t.ends.2 q.1).trans_lt
        (mul_lt_mul_of_pos_right (by linarith [q.2]) t.ends.1)
    have b := pow_lt_pow_left₀ a (abs_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [sq_abs] at b

#print axioms repeated
#print axioms endpoints
end
end Passive.MomentSplit.Jet
