import Passive.Euclid
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A min-max argument for the actual synthesis maps in Sensor.residual.
Index k denotes the (k+1)-st eigenvalue. -/
namespace Passive.Principal
noncomputable section
open Finset Sensor Leak
variable {n k : ℕ} {G : Space n →ₗ[ℝ] Space n}

theorem dim (n : ℕ) : Module.finrank ℝ (Space n) = n := by simp [Space]

abbrev values (h : G.IsSymmetric) := h.eigenvalues (dim n)
abbrev axes (h : G.IsSymmetric) := h.eigenvectorBasis (dim n)

def columns (b : OrthonormalBasis (Fin n) ℝ (Space n)) (hk : k ≤ n) :
    V k →ₗ[ℝ] Space n where
  toFun x := ∑ i, x i • b (Fin.castLE hk i)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem selected (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (hk : k ≤ n) (j : Fin k) :
    columns b hk (Pi.single j 1) = b (Fin.castLE hk j) := by
  simp [columns,Pi.single_apply,ite_smul]

theorem decompose (h : G.IsSymmetric) (p : Space n) :
    inner ℝ p (G p) =
      ∑ i, values h i * (inner ℝ (axes h i) p)^2 := by
  rw [← (axes h).sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  have t := h.eigenvectorBasis_apply_self_apply (dim n) p i
  simp only [OrthonormalBasis.repr_apply_apply] at t
  rw [real_inner_comm (axes h i) p, t, RCLike.ofReal_real_eq_id, id_eq]
  unfold axes values
  ring

theorem parseval (b : OrthonormalBasis (Fin n) ℝ (Space n)) (p : Space n) :
    ‖p‖^2 = ∑ i, (inner ℝ (b i) p)^2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm p,pow_two]

theorem upper (h : G.IsSymmetric) (hk : k < n) (p : Space n)
    (zero : read (columns (axes h) hk.le) p = 0) :
    inner ℝ p (G p) ≤ values h ⟨k,hk⟩ * ‖p‖^2 := by
  rw [decompose h,parseval (axes h),mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i.val < k
  · have z := (read_zero _ _).mp zero (Pi.single ⟨i.val,hi⟩ 1)
    rw [selected] at z
    change inner ℝ (axes h i) p = 0 at z
    simp [z]
  · exact mul_le_mul_of_nonneg_right
      (h.eigenvalues_antitone (dim n) (show (⟨k,hk⟩ : Fin n) ≤ i from le_of_not_gt hi))
      (sq_nonneg _)

theorem missed (h : G.IsSymmetric) (hk : k < n) (A : V k →ₗ[ℝ] Space n) :
    ∃ p : Space n, p ≠ 0 ∧ read A p = 0 ∧ values h ⟨k,hk⟩ * ‖p‖^2 ≤ inner ℝ p (G p) := by
  let b := axes h
  let S := columns b (show k+1 ≤ n from hk)
  let R := (read A).comp S
  have fail : ¬ Function.Injective R := by
    intro inj
    have q := LinearMap.finrank_le_finrank_of_injective inj
    simp [V,Module.finrank_linearMap] at q
  rw [injective_iff_map_eq_zero] at fail
  push Not at fail
  obtain ⟨x,hx,nz⟩ := fail
  have nonzero : S x ≠ 0 := by
    intro z
    have t : ∑ i, x i • b (Fin.castLE (show k+1 ≤ n from hk) i) = 0 := z
    apply nz
    funext i
    exact Fintype.linearIndependent_iff.mp
      (b.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)) x t i
  refine ⟨S x,nonzero,hx,?_⟩
  rw [decompose h,parseval b,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i.val ≤ k
  · exact mul_le_mul_of_nonneg_right
      (h.eigenvalues_antitone (dim n) (show i ≤ (⟨k,hk⟩ : Fin n) from hi))
      (sq_nonneg _)
  · have z : inner ℝ (b i) (S x) = 0 := by
      change inner ℝ (b i) (∑ j, x j • b (Fin.castLE hk j)) = 0
      rw [inner_sum]
      apply sum_eq_zero
      intro j _
      have ne : i ≠ Fin.castLE hk j := by
        intro he
        apply hi
        rw [he]
        exact Nat.le_of_lt_succ j.isLt
      rw [real_inner_smul_right,b.orthonormal.2 ne,mul_zero]
    change values h _ * (inner ℝ (b i) (S x))^2 ≤ values h i * (inner ℝ (b i) (S x))^2
    simp [z]

#print axioms upper
#print axioms missed
end
end Passive.Principal
