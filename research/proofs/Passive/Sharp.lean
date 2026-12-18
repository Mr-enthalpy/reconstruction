import Passive.Fold

/-! The uniform threshold is optimal among unrestricted real leakage columns. -/
namespace Passive.Leak
noncomputable section
open Finset Boundary

theorem parity (η : ℝ) (m : ℕ) :
    p η 0 (2*m) = 0 ∧ p η 0 (2*m+1) = (-η)^m := by
  induction m with
  | zero => simp [p]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [p,ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem opposite (η : ℝ) (j : ℕ) : p η 0 (j+1)*p η 0 j = 0 := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    rw [p]
    linarith [congrArg (fun a => η*a) ih]

theorem prev_energy (η : ℝ) (m : ℕ) :
    (1-η^2)*E (prev (2*m) η 0) = 1-(η^2)^m := by
  unfold E prev
  rw [Fin.sum_univ_eq_sum_range (fun j => p η 0 j ^ 2)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,(parity η m).1,(parity η m).2,
      ← pow_mul,Nat.mul_comm m 2,pow_mul,neg_sq,pow_succ (η^2) m]
    linarith

theorem zero_ray (η : ℝ) (m : ℕ) (hm : 0 < m) :
    ray (2*m) η 0 ≠ 0 := by
  intro h
  have z := congrFun h ⟨0,by omega⟩
  simp [ray,p] at z

theorem cancel_column {η : ℝ} {n : ℕ} (hη : 0 < η)
    (hs : 0 < E (prev n η 0)) :
    ∃ a : ℝ, a < 0 ∧ ∃ b : V n, b = a • prev n η 0 ∧ 1 + η * dot (prev n η 0) b = 0 ∧ dot (ray n η 0) b = 0 ∧
      T η b (ray n η 0) = 0 ∧ η^2 * E b * E (prev n η 0) = 1 := by
  let v := prev n η 0
  let a := -1/(η*E v)
  let b := a • v
  have ap : a*(η*E v) = -1 := div_mul_cancel₀ _ (mul_pos hη hs).ne'
  have h : 1+η*dot v b = 0 := by
    have e : dot v b = a*E v := by
      unfold dot E b
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]; linarith
  have g : dot (ray n η 0) b = 0 := by
    apply sum_eq_zero
    intro i _
    change p η 0 (i.val+1) * (a * p η 0 i.val) = 0
    rw [mul_left_comm,opposite,mul_zero]
  refine ⟨a,div_neg_of_neg_of_pos (by norm_num) (mul_pos hη hs),b,rfl,h,g,?_,?_⟩
  · funext j
    rw [transform,mix,h,g]
    simp
  · have e : E b = a^2*E v := by rw [← sq,scale,mul_pow,sq_abs,sq]
    rw [e]
    change η^2 * (a^2*E v)*E v = 1
    calc
      _ = (a*(η*E v))^2 := by ring
      _ = 1 := by rw [ap]; norm_num

/-- Any uniform relaxation of the squared threshold admits a nontrivial
kernel at z = 0. No Toeplitz-realizability assumption on b is made here. -/
theorem sharp {η C : ℝ} (hη : 0 < η) (hi : η < 1) (hc : 1-η^2 < C) :
    ∃ m : ℕ, 0 < m ∧ (∃ k, m = 2*k+2) ∧ ∃ b : V (2*m),
      (∃ a : ℝ, a < 0 ∧ b = a • prev (2*m) η 0) ∧ η^2 * E b < C ∧
      ray (2*m) η 0 ≠ 0 ∧ T η b (ray (2*m) η 0) = 0 ∧
      1 + η * dot (prev (2*m) η 0) b = 0 ∧ dot (ray (2*m) η 0) b = 0 := by
  have h : η^2 < 1 := by nlinarith
  have c : 0 < C := by linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hc) c) h
  let m := 2*k+2
  have hm := lt_of_le_of_lt (pow_le_pow_of_le_one (sq_nonneg η) h.le (by unfold m; omega : k ≤ m)) hk
  rw [lt_div_iff₀ c] at hm
  have pm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at hm; linarith)
  have he := prev_energy η m
  have p : 1 < C*E (prev (2*m) η 0) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr h.le)
    rw [mul_left_comm,he]
    linarith
  have q : 0 < E (prev (2*m) η 0) := pos_of_mul_pos_right (by linarith : 0 < C*E _) c.le
  obtain ⟨a,ha,b,eb,u,v,z,r⟩ := cancel_column hη q
  refine ⟨m,pm,⟨k,rfl⟩,b,⟨a,ha,eb⟩,?_,zero_ray η m pm,z,u,v⟩
  exact lt_of_mul_lt_mul_right (r.trans_lt p) q.le

#print axioms sharp
end
end Passive.Leak
