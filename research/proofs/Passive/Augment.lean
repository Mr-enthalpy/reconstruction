import Passive.Joint

/-! Build the right inverse used by the nonlinear collision lemma from
the same data that give the fixed-state width estimate. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {d n : ℕ} {a b τ L : ℝ} {o : Fin d} {K : Camera d n}
  {N : Ratios a b → Space n}

def invBound (τ L : ℝ) := 1/τ+L*(1+(1/τ)*(L*2))

theorem unit_bound (reg : Regular o K N τ L) (t : Ratios a b) :
    Cap (innerₗ (Space n) (N t)) 1 := by
  intro x
  rw [Real.norm_eq_abs]
  simpa only [reg.unit] using abs_real_inner_le_norm (N t) x

theorem augment (reg : Regular o K N τ L) (t : Ratios a b) {x : Space d} (hx : Valid o x) :
    ∃ J : Space n →ₗ[ℝ] Space d × ℝ, Cap J (invBound τ L) ∧
    ∀ y, K.op t (J y).1 + (J y).2 • K.slope x = y := by
  obtain ⟨B,hB,solve⟩ := reg.inverse t
  let m := innerₗ (Space n) (N t)
  let D := K.slope x
  have ht := reg.scale
  have hl := reg.pos
  have tr : τ ≤ |m D| := reg.transverse t x hx
  have ne := abs_pos.mp (ht.trans_le tr)
  let u : Space n →ₗ[ℝ] ℝ := (m D)⁻¹ • m
  let W : Space n →ₗ[ℝ] Space n := LinearMap.id - u.smulRight D
  have f (y : Space n) : W y = y - u y • D := rfl
  have e (y : Space n) : m (W y) = 0 := by
    rw [f,map_sub,map_smul,smul_eq_mul]
    change m y - ((m D)⁻¹ * m y) * m D = 0
    rw [mul_right_comm,inv_mul_cancel₀ ne,one_mul,sub_self]
  have q (y : Space n) : ‖u y‖ ≤ 1/τ * ‖y‖ := by
    have h : |m y| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using unit_bound reg t y
    change ‖(m D)⁻¹ * m y‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_inv,one_div]
    exact mul_le_mul (inv_anti₀ ht tr) h (abs_nonneg _) (by positivity)
  refine ⟨(B.comp W).prod u,?_,?_⟩
  · intro y
    rw [Prod.norm_def]
    have g : ‖D‖ ≤ L*2 := (reg.slope x).trans (mul_le_mul_of_nonneg_left hx.2.2 hl.le)
    have b : ‖W y‖ ≤ (1+(1/τ)*(L*2))*‖y‖ := by
      rw [f]
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      linarith [mul_le_mul (q y) g (norm_nonneg _) (by positivity)]
    apply max_le
    · change ‖B (W y)‖ ≤ _
      apply ((hB _).trans (mul_le_mul_of_nonneg_left b hl.le)).trans
      unfold invBound
      linarith [div_nonneg zero_le_one ht.le, mul_nonneg (by positivity : 0 ≤ 1/τ) (norm_nonneg y)]
    · apply (q y).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  · intro y
    change K.op t (B (W y)) + u y • D = y
    rw [solve _ (e y),f,sub_add_cancel]

#print axioms augment
end
end Passive.Sensor
