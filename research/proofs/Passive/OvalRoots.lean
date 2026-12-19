import Passive.SweepLog

namespace Passive.Ellipse
noncomputable section
open Real
variable {η s : ℝ}

structure Range (η s : ℝ) : Prop where
  lo : 0 ≤ η
  hi : η ≤ 1/64
  left : 0 ≤ s
  right : s ≤ 65/256

theorem scaled {l t : ℝ} (lo : 0 ≤ η) (hi : η ≤ 1/64)
    (a : 0 ≤ t) (b : t ≤ 1/4) (p : 0 ≤ l) (q : l ≤ 1) :
    Range η ((1+l*η)*t) := by
  refine ⟨lo,hi,by positivity,?_⟩
  have e : 1+l*η ≤ 65/64 := by nlinarith
  exact (mul_le_mul e b a (by norm_num)).trans (by norm_num)

theorem root_pair (h : Range η s) :
    ∃ z w : ℂ, z+w = s ∧ z*w = η ∧ ‖z‖ ≤ 65/256 ∧ ‖w‖ ≤ 65/256 := by
  obtain ⟨l,u,a,b⟩ := h
  by_cases q : 0 ≤ s^2-4*η
  · let r := √(s^2-4*η)
    have j : r^2 = s^2-4*η := sq_sqrt q
    have g : 0 ≤ r := sqrt_nonneg _
    have k : r ≤ s := by nlinarith
    refine ⟨(((s+r)/2:ℝ):ℂ),(((s-r)/2:ℝ):ℂ),?_,?_,?_,?_⟩
    · rw [← Complex.ofReal_add]; congr 1; ring
    · rw [← Complex.ofReal_mul]; congr 1; nlinarith
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
  · let z : ℂ := ⟨s/2,√(4*η-s^2)/2⟩
    have j := sq_sqrt (by linarith : 0 ≤ 4*η-s^2)
    have m : Complex.normSq z = η := by
      rw [Complex.normSq_apply]; dsimp only [z]; nlinarith
    have r : ‖z‖ ≤ 65/256 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),Complex.sq_norm,m]
      norm_num
      linarith
    exact ⟨z,starRingEnd ℂ z,by rw [Complex.add_conj]; congr 1; dsimp [z]; ring,
      by rw [Complex.mul_conj,m],r,by rwa [Complex.norm_conj]⟩

def P (η s : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => s
  | n+2 => s*P η s (n+1) - η*P η s n

theorem powers {z w : ℂ} (a : z+w = s) (b : z*w = η) (n : ℕ) :
    (P η s n:ℂ) = z^n+w^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]; norm_num
  | one => simpa [P] using a.symm
  | more n i j =>
    rw [P,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,i,j,← a,← b]
    ring

theorem bound (h : Range η s) (n : ℕ) : |P η s n| ≤ 2*(65/256:ℝ)^n := by
  obtain ⟨z,w,a,b,l,r⟩ := root_pair h
  rw [← Real.norm_eq_abs,← Complex.norm_real,powers a b,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_pow,norm_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) l _) (pow_le_pow_left₀ (norm_nonneg _) r _)

#print axioms root_pair
#print axioms bound
end
end Passive.Ellipse
