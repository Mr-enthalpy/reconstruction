import Passive.Critical

/-! Separation-dependent conversion of a measured polynomial loss to
squared distance. No uniqueness of the nearest candidate is needed. -/
namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M : Table}
  {l : List ℝ} {δ t r : ℝ}

def spaced (l : List ℝ) (δ : ℝ) := l.Pairwise fun v u => 2*δ ≤ |v-u|

theorem all_far (a : 0 ≤ δ) (b : ∀ v ∈ l, δ ≤ |t-v|) :
    δ^l.length ≤ |roots l t| := by
  induction l with
  | nil => simp [roots]
  | cons u l ih =>
    rw [List.length_cons,pow_succ',roots,abs_mul]
    exact mul_le_mul (b u (by simp)) (ih (fun v hv => b v (by simp [hv])))
      (by positivity) (abs_nonneg _)

theorem roots_lower (a : 0 ≤ δ) (h : spaced l δ) (b : 1 ≤ l.length)
    (c : 0 ≤ r) (d : ∀ v ∈ l, r ≤ |t-v|) :
    δ^(l.length-1)*r ≤ |roots l t| := by
  induction l with
  | nil => simp at b
  | cons v l ih =>
    have p := List.pairwise_cons.mp h
    have f := d v (by simp)
    rw [List.length_cons,Nat.add_sub_cancel,roots,abs_mul]
    by_cases q : ∀ u ∈ l, δ ≤ |t-u|
    · rw [mul_comm _ r]
      exact mul_le_mul f (all_far a q) (by positivity) (abs_nonneg _)
    push_neg at q
    obtain ⟨u,hu,he⟩ := q
    have g : δ ≤ |t-v| := by
      have k := abs_sub (t-u) (t-v)
      rw [show t-u-(t-v) = v-u by ring] at k
      linarith [p.1 u hu]
    have len : 1 ≤ l.length := List.length_pos_of_mem hu
    have k := ih p.2 len (fun y hy => d y (by simp [hy]))
    calc
      _ = δ * (δ^(l.length-1)*r) := by
        rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel len]
      _ ≤ _ := mul_le_mul g k (by positivity) (abs_nonneg _)

theorem roots_small (h : safe l) (a : 0 ≤ t ∧ t ≤ 1/4) : |roots l t| ≤ 1 := by
  induction l with
  | nil => simp [roots]
  | cons v l ih =>
    have q := h v (by simp)
    rw [roots,abs_mul]
    exact mul_le_one₀ (abs_le.mpr ⟨by linarith [a.1,q.2],by linarith [a.2,q.1]⟩)
      (abs_nonneg _) (ih (fun u hu => h u (by simp [hu])))

theorem roots_upper (h : safe l) (a : 0 ≤ t ∧ t ≤ 1/4) {u : ℝ} (b : u ∈ l) :
    |roots l t| ≤ |t-u| := by
  induction l with
  | nil => simp at b
  | cons v l ih =>
    have s : safe l := fun y hy => h y (by simp [hy])
    rw [roots,abs_mul]
    rcases List.mem_cons.mp b with f|f
    · rw [f]
      exact mul_le_of_le_one_right (abs_nonneg _) (roots_small s a)
    have q := h v (by simp)
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [a.1,q.2],by linarith [a.2,q.1]⟩)).trans (ih s f)

theorem Ensemble.distance (g : Ensemble n M w z x) (s : safe l)
    (a : 0 ≤ δ) (h : spaced l δ) (y : ι → ℝ)
    (b : 1 ≤ l.length) (p : ∀ i, y i ∈ l)
    (q : ∀ i, ∀ v ∈ l, |x i-y i| ≤ |x i-v|) :
    (δ^(l.length-1))^2 * (∑ i, w i * (x i-y i)^2) ≤ loss w x l ∧
    loss w x l ≤ ∑ i, w i * (x i-y i)^2 := by
  rw [loss,mul_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · have k := pow_le_pow_left₀ (by positivity) (roots_lower a h b (abs_nonneg _) (q i)) 2
    rw [mul_pow,sq_abs,sq_abs] at k
    linarith only [mul_le_mul_of_nonneg_left k (g.weight i)]
  · have k := pow_le_pow_left₀ (abs_nonneg _) (roots_upper s (g.power i) (p i)) 2
    rw [sq_abs,sq_abs] at k
    exact mul_le_mul_of_nonneg_left k (g.weight i)

#print axioms Ensemble.distance
end
end Passive.MomentSplit
