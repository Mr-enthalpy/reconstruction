import Passive.OvalReading

namespace Passive.Ellipse
noncomputable section
open Sensor Boundary Real Finset Arc
variable {n : ℕ} {e : ℝ}

/-- A killed nearest-neighbour walk in the order index.  Before degree n is
reached every transition stays in the window, except for the zero boundary. -/
theorem walk (lo : 0 ≤ e) (j i : ℕ) (hi : j+i ≤ n) :
    ∃ v : Space n, ‖v‖ ≤ 1 ∧ ∀ z : ℝ,
      inner ℝ (raw n e (-((1+e)*z))) v = z^j*p e ((1+e)*z) i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => exact ⟨0,by simp,by simp [p]⟩
    | succ i =>
      refine ⟨Sensor.source ⟨i,by omega⟩,(source_norm _).le,fun z => ?_⟩
      simp [Sensor.source,EuclideanSpace.inner_single_right,raw]
  | succ j ih =>
    cases i with
    | zero => exact ⟨0,by simp,by simp [p]⟩
    | succ i =>
      obtain ⟨u,a,b⟩ := ih (i+2) (by omega)
      obtain ⟨v,c,d⟩ := ih i (by omega)
      have pe : 0 < 1+e := by positivity
      refine ⟨(1+e)⁻¹ • (u+e • v),?_,fun z => ?_⟩
      · rw [norm_smul_of_nonneg (inv_nonneg.mpr pe.le),inv_mul_eq_div,div_le_iff₀ pe]
        apply (norm_add_le _ _).trans
        rw [norm_smul_of_nonneg lo]
        nlinarith
      · rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,b,d,p,pow_succ]
        field_simp
        ring

structure Chart (n : ℕ) (e : ℝ) where
  v : Fin n → Space n
  size : ∀ i, ‖v i‖ ≤ 1
  test : ∀ i z, inner ℝ (raw n e (-((1+e)*z))) (v i) = z^i.val

theorem chart_exists (n : ℕ) (lo : 0 ≤ e) : Nonempty (Chart n e) := by
  choose v a b using fun i : Fin n => walk lo i.val 1 (n := n) (by omega)
  exact ⟨⟨v,a,by simpa only [p,mul_one] using b⟩⟩

namespace Chart
variable (C : Chart n e)

def synthesis : Space n →ₗ[ℝ] Space n where
  toFun x := ∑ i, x i • C.v i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem evaluate (x : Space n) (z : ℝ) :
    inner ℝ (raw n e (-((1+e)*z))) (C.synthesis x) = (Exterior.poly n x).eval z := by
  have a := Exterior.value x (-z)
  rw [neg_neg,raw_dot,raw_zero] at a
  rw [a]
  simp [synthesis,inner_sum,real_inner_smul_right,C.test,geom]

theorem inject : Function.Injective C.synthesis := by
  rw [injective_iff_map_eq_zero]
  intro x h
  apply detects zero_lt_one 0
  intro t
  change inner ℝ (raw n 0 t.val) x = 0
  rw [← Exterior.value,← C.evaluate,h,inner_zero_right]

def change : Space n ≃ₗ[ℝ] Space n :=
  LinearEquiv.ofBijective C.synthesis ⟨C.inject,LinearMap.surjective_of_injective C.inject⟩

theorem est {M : ℝ} (x : Space n) (b : ∀ i, |x i| ≤ M) :
    ‖C.change x‖ ≤ n*M := by
  change ‖∑ i, x i • C.v i‖ ≤ _
  apply (norm_sum_le _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_card_nsmul univ
    (fun i => ‖x i • C.v i‖) M (by
      intro i _
      dsimp only
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (C.size i)).trans (b i))

theorem identity (x : Space n) (z : ℝ) :
    (Exterior.poly n (C.change.symm x)).eval z = inner ℝ (raw n e (-((1+e)*z))) x := by
  rw [← C.evaluate]
  exact congrArg (inner ℝ _) (C.change.apply_symm_apply x)

#print axioms walk
#print axioms chart_exists
#print axioms est
#print axioms identity
end Chart
end
end Passive.Ellipse
