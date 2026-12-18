import Passive.Normal

/-! One shared translation kernel, including its column outside the measured window. -/
namespace Passive.Leak
noncomputable section
open Finset
variable {n : ℕ} {η c l u : ℝ}

theorem old_test (b : V n) (hη : 0 ≤ η) (hi : η ≤ 1/64)
    (h : Real.sqrt 2 * η * (∑ i, |b i|) ≤ c) :
    η^2 * E b ≤ c^2 * (1-η^2) := by
  have a : E b ≤ (∑ i, |b i|)^2 := by
    simpa only [sq_abs,E] using sum_sq_le_sq_sum_of_nonneg
      (s := univ) (f := fun i => |b i|) (fun i _ => abs_nonneg _)
  have g : (Real.sqrt 2 * η * (∑ i, |b i|))^2 ≤ c^2 :=
    pow_le_pow_left₀ (by positivity) h _
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at g
  linarith [mul_le_mul_of_nonneg_left a (sq_nonneg η),
    mul_nonneg (sq_nonneg c) (by nlinarith : 0 ≤ 1/2-η^2)]

def col (n : ℕ) (h : ℤ → ℝ) (j : ℤ) : V n := fun i => h (i.val-j)
def Dual (h : ℤ → ℝ) (L : V n →ₗ[ℝ] V n) :=
  ∀ v : V n, ∀ j : ℕ, j < n → dot (L v) (col n h j) = atN v j
def Spill (h : ℤ → ℝ) (b : V n) :=
  col n h (-1) = ∑ i : Fin n, b i • col n h i.val

def Pixels (η z : ℝ) (h : ℤ → ℝ) (v : V n) :=
  ∀ j : ℕ, j+1 < n → dot v (col n h (j+1) - z • col n h j + η • col n h (j-1)) = 0

theorem pull {h : ℤ → ℝ} {b : V n} {L : V n →ₗ[ℝ] V n} (hn : 2 ≤ n) (d : Dual h L)
    (s : Spill h b) (η z : ℝ) (v : V n) : Pixels η z h (L v) ↔ Normal η z b v := by
  have spill : dot (L v) (col n h (-1)) = dot v b := by
    rw [s]
    simp only [dot,sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have p : ∑ j, L v j * col n h i.val j = v i := by
      simpa [dot,atN] using d v i i.isLt
    rw [← p,sum_mul]
    apply sum_congr rfl
    intros; ring
  have decom (j : ℕ) (hj : j+1 < n) :
      dot (L v) (col n h (j+1) - z • col n h j + η • col n h (j-1)) =
        atN v (j+1) - z*atN v j + η*dot (L v) (col n h (j-1)) := by
    rw [← d v (j+1) hj,← d v j (by omega)]
    simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib,Nat.cast_add,Nat.cast_one]
    apply sum_congr rfl
    intros; ring
  have eq0 := decom 0 (by omega)
  rw [Nat.cast_zero,zero_sub,spill] at eq0
  have eqj (j : ℕ) (hj : j+2 < n) := decom (j+1) hj
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at eqj
  constructor
  · intro p
    refine ⟨eq0.symm.trans (p 0 (by omega)),?_⟩
    intro j hj
    have a := eqj j hj
    rw [d v j (by omega)] at a
    apply a.symm.trans
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using p (j+1) hj
  · rintro ⟨p,q⟩ (_|j) hj
    · exact eq0.trans p
    · have a := eqj j hj
      rw [d v j (by omega)] at a
      simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using a.trans (q j hj)

theorem pixel_line {h : ℤ → ℝ} {b : V n} {L : V n →ₗ[ℝ] V n} (hn : 2 ≤ n)
    (d : Dual h L) (s : Spill h b) (hl : 0 < l) (hb : Bounds L l u)
    (z : ℝ) (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (a : η^2 * E b ≤ c^2 * (1-η^2)) :
    L (T η b (ray n η z)) ≠ 0 ∧
    ∀ w, Pixels η z h w ↔ ∃ r : ℝ, w = r • L (T η b (ray n η z)) := by
  obtain ⟨ne,eq⟩ := unique_normal hn b z hi hc ht a
  obtain ⟨inj,sur⟩ := asEquiv hl hb
  refine ⟨fun e => ne (inj (e.trans (map_zero L).symm)),?_⟩
  intro w
  obtain ⟨v,rfl⟩ := sur w
  rw [pull hn d s,eq]
  exact exists_congr fun r => by rw [← map_smul L,inj.eq_iff]

#print axioms old_test
#print axioms pull
#print axioms pixel_line
end
end Passive.Leak
