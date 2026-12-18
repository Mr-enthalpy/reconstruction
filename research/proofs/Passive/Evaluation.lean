import Passive.Cosine

/-! Sharp evaluation constant, including the common endpoints of the
Chebyshev modes. All averages are continuous integrals, not node sums. -/
namespace Passive.Cosine
noncomputable section
open Real Finset
variable {n : ℕ} {f : ℝ → ℝ}

def weight (j : ℕ) : ℝ := if j = 0 then 1 else 2

def kernel (n : ℕ) (x θ : ℝ) :=
  ∑ j ∈ range n, (weight j * wave j x) * wave j θ

theorem polynomial (n : ℕ) (x : ℝ) : Series n (kernel n x) :=
  Series.sum (range n) (fun j θ => weight j * wave j x * wave j θ)
    (fun _ h => .mul _ (.basis _ (mem_range.mp h)))

theorem reproduce (h : Series n f) (x : ℝ) :
    avg (fun θ => kernel n x θ * f θ) = f x := by
  have hc := (polynomial n x).cont
  induction h with
  | zero => simp
  | mul a hf ih =>
    simp_rw [mul_left_comm (kernel n x _) a]
    rw [avg_mul,ih]
  | add hf hg ih ig =>
    simp_rw [mul_add]
    rw [avg_add (hc.mul hf.cont) (hc.mul hg.cont),ih,ig]
  | basis i hi =>
    unfold kernel
    simp_rw [sum_mul]
    rw [avg_sum (range n) (fun j θ => weight j * wave j x * wave j θ * wave i θ)
      (by intros; unfold wave; fun_prop)]
    simp_rw [mul_assoc (weight _ * wave _ x), avg_mul,orthogonal]
    rw [sum_eq_single_of_mem i (mem_range.mpr hi) (fun j _ hj => by simp [hj])]
    by_cases h : i = 0 <;> simp [weight,h]
    ring

theorem total (hn : 0 < n) : ∑ j ∈ range n, weight j = 2*(n:ℝ)-1 := by
  have w : ∀ j, weight j = 2 - (if j = 0 then 1 else 0) := by
    intro j; unfold weight; split <;> norm_num
  simp_rw [w,sum_sub_distrib]
  simp [hn,mul_comm]

theorem diagonal_upper (hn : 0 < n) (x : ℝ) :
    kernel n x x ≤ 2*(n:ℝ)-1 := by
  rw [← total hn]
  apply sum_le_sum
  intro j _
  have w : 0 ≤ weight j := by unfold weight; split <;> norm_num
  rw [mul_assoc,← pow_two]
  exact mul_le_of_le_one_right w (cos_sq_le_one _)

theorem evaluation (hn : 0 < n) (h : Series n f) (x : ℝ) :
    (f x)^2 ≤ (2*(n:ℝ)-1) * avg (fun θ => (f θ)^2) := by
  let c := 2*(n:ℝ)-1
  have pos : 0 < c := by
    have m : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold c; linarith
  have K := polynomial n x
  have p := K.cont
  have q := h.cont
  have test (θ : ℝ) :
      (2*c*f x) * (kernel n x θ * f θ) ≤
        c^2 * (f θ)^2 + (f x)^2 * (kernel n x θ * kernel n x θ) := by
    linarith [sq_nonneg (c*f θ-f x*kernel n x θ)]
  have u := avg_le (f := fun θ => (2*c*f x) * (kernel n x θ * f θ))
    (g := fun θ => c^2*(f θ)^2 + (f x)^2 * (kernel n x θ * kernel n x θ))
    (by fun_prop) (by fun_prop) test
  rw [avg_add (by fun_prop) (by fun_prop),avg_mul,avg_mul,avg_mul,
    reproduce h,reproduce K] at u
  have d : kernel n x x ≤ c := diagonal_upper hn x
  change (f x)^2 ≤ c * _
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg (f x))]

/-- At the endpoint, the bound is attained inside the polynomial class. -/
theorem endpoint (hn : 0 < n) :
    kernel n 0 0 = 2*(n:ℝ)-1 ∧
      avg (fun θ => (kernel n 0 θ)^2) = 2*(n:ℝ)-1 := by
  have e : kernel n 0 0 = 2*(n:ℝ)-1 := by
    simpa [kernel,wave] using total hn
  exact ⟨e, by simpa only [pow_two] using (reproduce (polynomial n 0) 0).trans e⟩

#print axioms reproduce
#print axioms evaluation
#print axioms endpoint
end
end Passive.Cosine
