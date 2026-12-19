import Passive.OvalPrefix

namespace Passive.Oval
noncomputable section
open Sensor Real Finset
variable {e s : ℝ} {n m : ℕ}

theorem finite_tail (m : ℕ) : ∑ i : Fin m, ((1/2:ℝ)^i.val)^2 ≤ 2 := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_pow,Fin.val_succ,pow_succ (1/2:ℝ),mul_pow,← sum_mul]
    linarith

theorem tail_bound (h : Ellipse.Range e s) (n m : ℕ) :
    ‖rays (n+m) e s - appendMap n m (rays n e s)‖ ≤ 4*(1/2:ℝ)^n := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,Fin.sum_univ_add]
  have z (i : Fin n) :
      (rays (n+m) e s - appendMap n m (rays n e s)) (Fin.castAdd m i) = 0 := by
    simp [appendMap,coords,Long.pad,entry]
  have r (i : Fin m) :
      (rays (n+m) e s - appendMap n m (rays n e s)) (Fin.natAdd n i) =
      rays (n+m) e s (Fin.natAdd n i) := by
    simp [appendMap,coords,Long.pad]
  simp only [z,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,
    zero_add,r,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, (2*(1/2:ℝ)^n)^2 * ((1/2:ℝ)^i.val)^2 := by
      apply sum_le_sum
      intro i _
      rw [← mul_pow,mul_assoc,← pow_add]
      exact pow_le_pow_left₀ (abs_nonneg _) (entry_bound h (Fin.natAdd n i)) 2
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (finite_tail m) (sq_nonneg (2*(1/2:ℝ)^n))]

theorem split_norm (p : Space (n+m)) :
    ‖p - appendMap n m (headMap n m p)‖^2 + ‖headMap n m p‖^2 = ‖p‖^2 := by
  rw [norm_sub_sq_real,append_norm,real_inner_comm,adj,real_inner_self_eq_norm_sq]
  ring

theorem rem_bound (h : Ellipse.Range e s) (p : Space (n+m)) :
    |inner ℝ (rays (n+m) e s) p - inner ℝ (rays n e s) (headMap n m p)| ≤
      4*(1/2:ℝ)^n * ‖p - appendMap n m (headMap n m p)‖ := by
  have j := abs_real_inner_le_norm (rays (n+m) e s - appendMap n m (rays n e s))
    (p - appendMap n m (headMap n m p))
  rw [inner_sub_right,inner_sub_left,adj,real_inner_comm _ (rays (n+m) e s - _),adj,
    map_sub,ray_head] at j
  have a : headMap n m (appendMap n m (rays n e s)) = rays n e s := by
    ext i
    simp [headMap,appendMap,coords,Long.cut,Long.pad]
  rw [a,sub_self,inner_zero_right,sub_zero] at j
  exact j.trans (mul_le_mul_of_nonneg_right (tail_bound h n m) (norm_nonneg _))

#print axioms tail_bound
#print axioms split_norm
#print axioms rem_bound
end
end Passive.Oval
