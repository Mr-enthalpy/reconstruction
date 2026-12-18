import Passive.Angle

/-! A bounded right inverse without assuming it in the physical model. -/
namespace Passive.Sensor
noncomputable section
open Split Kernel Module
variable {d n : ℕ} {K : Space d →ₗ[ℝ] Space n} {N : Space n}

theorem off_norm (y : Space n) (unit : ‖N‖ = 1) : ‖offLine y N‖ ≤ ‖y‖ := by
  by_cases h : offLine y N = 0
  · rw [h,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [← pow_two,← real_inner_self_eq_norm_sq,off_eq _ _ _ (off_normal y N unit)]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem range_eq (dim : n = d+1) (inj : Function.Injective K)
    (unit : ‖N‖ = 1) (ann : ∀ x, inner ℝ N (K x) = 0) :
    LinearMap.range K = LinearMap.ker (innerₗ (Space n) N) := by
  have lt : LinearMap.ker (innerₗ (Space n) N) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro bad
    have p : N ∈ LinearMap.ker (innerₗ (Space n) N) := by rw [bad];trivial
    change inner ℝ N N = 0 at p
    rw [real_inner_self_eq_norm_sq,unit] at p
    norm_num at p
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact ann x
  · have p := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top,finrank_euclideanSpace_fin] at p
    rw [LinearMap.finrank_range_of_inj inj,finrank_euclideanSpace_fin]
    exact Nat.le_of_lt_succ (p.trans_eq dim)

theorem bounded_inverse (dim : n = d+1) (lower : ∀ x, ‖x‖ ≤ 2*‖K x‖)
    (unit : ‖N‖ = 1) (ann : ∀ x, inner ℝ N (K x) = 0) :
    ∃ B : Space n →ₗ[ℝ] Space d, Cap B 2 ∧ ∀ y, inner ℝ N y = 0 → K (B y) = y := by
  have inj : Function.Injective K := by
    intro x y h
    have z := lower (x-y)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp z)
  let P : Space n →ₗ[ℝ] Space n := LinearMap.id - (innerₗ (Space n) N).smulRight N
  have inside (y : Space n) : P y ∈ LinearMap.range K := by
    rw [range_eq dim inj unit ann]
    exact off_normal y N unit
  let B := (LinearEquiv.ofInjective K inj).symm.toLinearMap.comp
    (P.codRestrict (LinearMap.range K) inside)
  have eq (y : Space n) : K (B y) = offLine y N :=
    LinearEquiv.ofInjective_symm_apply K (h := inj) ⟨P y,inside y⟩
  refine ⟨B,fun y => ?_,fun y hy => ?_⟩
  · have h := lower (B y)
    rw [eq] at h
    linarith [off_norm y unit]
  · rw [eq,offLine,hy,zero_smul,sub_zero]

#print axioms bounded_inverse
end
end Passive.Sensor
