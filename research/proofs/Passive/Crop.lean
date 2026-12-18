import Passive.Envelope

/-! Dimension-independent bounds for the Euclidean operator of any rectangular crop. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split

variable {d n : ℕ} {M : ℝ}

def crop (d n : ℕ) (g : ℤ → ℝ) : Space d →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 fun i : Fin n => ∑ j : Fin d, g (i.val-j.val : ℤ)*x j
  map_add' x y := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.mul_sum,mul_left_comm]

theorem apply_crop (g : ℤ → ℝ) (x : Space d) (i : Fin n) :
    crop d n g x i = ∑ j : Fin d, g (i.val-j.val : ℤ)*x j := rfl

theorem crop_sub (g f : ℤ → ℝ) :
    crop d n (fun j => g j-f j) = crop d n g-crop d n f := by
  ext x i
  simp [apply_crop,sub_mul,sum_sub_distrib]

theorem crop_shift (g : ℤ → ℝ) (j : Fin d) (i : Fin n) :
    crop d n g (source j) i = g (i.val-j.val : ℤ) := by
  simp [apply_crop,source,EuclideanSpace.single_apply]

theorem line (a : Fin d → ℝ) (x : Space d) (b : ∑ j, |a j| ≤ M) :
    (∑ j, a j*x j)^2 ≤ M*∑ j, |a j| *(x j)^2 := by
  have e := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt |a j|)
    (fun j => Real.sqrt |a j| * |x j|)
  simp only [← mul_assoc,← pow_two,Real.sq_sqrt (abs_nonneg _),mul_pow,sq_abs] at e
  have l := abs_sum_le_sum_abs (fun j => a j*x j) univ
  simp only [abs_mul] at l
  have h := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at h
  exact h.trans (e.trans (mul_le_mul_of_nonneg_right b
    (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))

theorem schur (g : ℤ → ℝ) (hp : 0 ≤ M)
    (rows : ∀ i : Fin n, ∑ j : Fin d, |g (i.val-j.val : ℤ)| ≤ M)
    (cols : ∀ j : Fin d, ∑ i : Fin n, |g (i.val-j.val : ℤ)| ≤ M) :
    Cap (crop d n g) M := by
  intro x
  have b : ‖crop d n g x‖^2 ≤ (M*‖x‖)^2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,apply_crop]
    calc
      _ ≤ ∑ i : Fin n, M*∑ j : Fin d, |g (i.val-j.val : ℤ)| *(x j)^2 :=
        sum_le_sum fun i _ => line _ _ (rows i)
      _ ≤ _ := by
        rw [← mul_sum,sum_comm,pow_two, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hp
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)
  nlinarith [mul_nonneg hp (norm_nonneg x)]

def Budget (g : ℤ → ℝ) (M : ℝ) :=
  0 ≤ M ∧ ∀ k : ℤ, ∀ n : ℕ, (∑ i : Fin n, |g (k+i.val)| ≤ M) ∧
    (∑ i : Fin n, |g (k-i.val)| ≤ M)

theorem Budget.bound {g : ℤ → ℝ} (b : Budget g M) (d n : ℕ) :
    Cap (crop d n g) M := by
  apply schur _ b.1 (fun i => (b.2 i.val d).2)
  intro j
  simpa only [neg_add_eq_sub] using (b.2 (-(j.val:ℤ)) n).1

theorem major {g : ℤ → ℝ} (k : ℤ) (hp : 0 ≤ M)
    (b : ∀ i, |g i| ≤ M*weight (k+i)) : Budget g (M*6) := by
  refine ⟨by positivity,fun z n => ⟨?_,?_⟩⟩
  · have a := sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) => b (z+i.val))
    simp only [← add_assoc,← mul_sum] at a
    exact a.trans (mul_le_mul_of_nonneg_left (forward_sum (k+z) n) hp)
  · have a := sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) => b (z-i.val))
    simp only [← add_sub_assoc,← mul_sum] at a
    exact a.trans (mul_le_mul_of_nonneg_left (reverse_sum (k+z) n) hp)

#print axioms schur
#print axioms major
end
end Passive.Aperture
