import Passive.Exterior

namespace Passive.Exterior
noncomputable section
open Real Polynomial Finset Cosine
variable {a b M : ℝ} {n : ℕ} {p : ℝ[X]}

def offset (a b : ℝ) := (a+b)/(b-a)
def scale (a b : ℝ) := 2/(b-a)
def rate (a b z : ℝ) := height (offset a b + scale a b * z)
def wall (a b : ℝ) := T (offset a b) (scale a b)
def arg (a b θ : ℝ) := -(a+b)/2+(b-a)/2*cos θ

theorem on_wall (h : a < b) (θ : ℝ) (j : ℕ) :
    (wall a b j).eval (arg a b θ) = wave j θ := by
  apply trig
  unfold offset scale arg
  have ne := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem reach (ab : a < b) {z : ℝ} (hz : z ∈ Set.Icc (-b) (-a)) :
    ∃ θ, arg a b θ = z := by
  let t := (2*z+a+b)/(b-a)
  have d := sub_pos.mpr ab
  have l : -1 ≤ t := (le_div_iff₀ d).mpr (by linarith [hz.1])
  have u : t ≤ 1 := (div_le_iff₀ d).mpr (by linarith [hz.2])
  refine ⟨arccos t,?_⟩
  rw [arg,cos_arccos l u]
  unfold t
  field_simp
  ring

theorem series (a b : ℝ) (h : p.natDegree < n) :
    Series n (fun θ => p.eval (arg a b θ)) := by
  simp_rw [eval_eq_sum_range' h]
  exact Series.sum _ (fun i θ => p.coeff i * arg a b θ ^ i)
    (fun i hi => .mul _ ((powers _ _ i).mono (mem_range.mp hi)))

theorem expansion (ab : a < b) (h : p.natDegree < n) :
    p = ∑ j ∈ range n, C (weight j * moment j (fun θ => p.eval (arg a b θ))) * wall a b j := by
  let f := fun θ => p.eval (arg a b θ)
  have hf := series a b h
  apply eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (neg_lt_neg ab)).mono
  intro z hz
  obtain ⟨θ,rfl⟩ := reach ab hz
  rw [Set.mem_setOf_eq,eval_finset_sum]
  simp only [eval_mul,eval_C,on_wall ab]
  have g := reproduce hf θ
  unfold kernel at g
  simp_rw [sum_mul] at g
  rw [avg_sum (range n) (fun j u => weight j * wave j θ * wave j u * f u)
    (by intro j _; have := hf.cont; unfold wave f; fun_prop)] at g
  refine g.symm.trans (sum_congr rfl ?_)
  intro j _
  simp_rw [mul_assoc (weight _ * wave _ θ),avg_mul]
  unfold moment f
  ring

theorem moment_bound {f : ℝ → ℝ} (hf : Continuous f) (bd : ∀ θ, |f θ| ≤ M) (j : ℕ) :
    |moment j f| ≤ M := by
  have v (θ : ℝ) : |wave j θ*f θ| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (bd θ)
  have c : Continuous (fun θ => wave j θ*f θ) := by unfold wave; fun_prop
  apply abs_le.mpr
  constructor
  · simpa only [avg_const,moment] using
      avg_le (continuous_const (y := -M)) c (fun θ => (abs_le.mp (v θ)).1)
  · simpa only [avg_const,moment] using
      avg_le c (continuous_const (y := M)) (fun θ => (abs_le.mp (v θ)).2)

theorem coefficients (lo : 0 ≤ a) (ab : a < b) (h : p.natDegree < n)
    (bd : ∀ z ∈ Set.Icc (-b) (-a), |p.eval z| ≤ M) (i : ℕ) :
    |p.coeff i| ≤ n * (2*M*exp (n * rate a b 1)) := by
  let f := fun θ => p.eval (arg a b θ)
  have v (θ : ℝ) : |f θ| ≤ M := by
    apply bd
    unfold arg
    constructor <;> nlinarith [neg_one_le_cos θ,cos_le_one θ]
  have ha : 1 ≤ offset a b := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
  have hb : 0 ≤ scale a b := div_nonneg (by norm_num) (sub_nonneg.mpr ab.le)
  conv_lhs => rw [expansion ab h,finset_sum_coeff]
  apply (abs_sum_le_sum_abs _ _).trans
  have e := sum_le_card_nsmul (range n)
    (fun j => |(C (weight j * moment j f) * wall a b j).coeff i|)
    (2*M*exp (n*rate a b 1)) (by
      intro j hj
      dsimp only
      rw [coeff_C_mul,abs_mul,abs_mul]
      have w : |weight j| ≤ 2 := by unfold weight; split <;> norm_num
      have m := moment_bound (series a b h).cont v j
      have t : |(wall a b j).coeff i| ≤ exp (n*rate a b 1) := by
        rw [rate,mul_one]
        exact coeff_bound ha hb i j n (mem_range.mp hj).le
      exact mul_le_mul (mul_le_mul w m (abs_nonneg _) (by norm_num)) t
        (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans m)))
  simpa only [card_range,nsmul_eq_mul] using e

#print axioms expansion
#print axioms coefficients
end
end Passive.Exterior
