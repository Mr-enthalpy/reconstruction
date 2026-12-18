import Passive.Kernel
import Passive.Widths
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Passive.Sensor
noncomputable section
open Split Leak
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d n k : ℕ}

def coords (n : ℕ) : Space n ≃ₗ[ℝ] V n := WithLp.linearEquiv 2 ℝ (V n)
def plus (x : Space d) : Space d := WithLp.toLp 2 fun i => max (x i) 0

theorem norm_coords (y : Space n) : len (coords n y) = ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem parts : Parts (plus (d := d)) := by
  constructor
  · ext i; change max (0:ℝ) 0 = 0; simp
  · intro x
    ext i
    change max (x i) 0 - max (-(x i)) 0 = x i
    rcases le_total (x i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)]; ring
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
  · intro x y
    have a : ‖plus x - plus y‖^2 ≤ ‖x-y‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs (x i) (y i) 0) _
    nlinarith [norm_nonneg (x-y)]

def Valid (o : Fin d) (x : Space d) :=
  (∀ i, 0 ≤ x i) ∧ 1 ≤ x o ∧ ‖x‖ ≤ 2

def source (o : Fin d) := EuclideanSpace.single o (1:ℝ)
theorem source_norm (o : Fin d) : ‖source o‖ = 1 := by simp [source]

theorem add_light {x w : Space d} {o : Fin d} {R : ℝ} (hx : Valid o x)
    (room : ‖x‖ + R ≤ 2) (hw : ‖w‖ ≤ R) : Valid o (x+plus w) := by
  have pos (i : Fin d) : 0 ≤ plus w i := le_max_right _ _
  exact ⟨fun i => add_nonneg (hx.1 i) (pos i),hx.2.1.trans (le_add_of_nonneg_right (pos o)),
    (norm_add_le _ _).trans (by linarith [parts.small w])⟩

theorem source_valid (o : Fin d) : Valid o (source o) := by
  refine ⟨fun i => ?_,by simp [source],by rw [source_norm];norm_num⟩
  simp only [source,EuclideanSpace.single_apply]
  split <;> norm_num

/-- A weight matrix represented by its synthesis map. Each coordinate of
the observation is a dot product with one column. -/
def read (A : V k →ₗ[ℝ] Space n) : Space n →ₗ[ℝ] (V k →ₗ[ℝ] ℝ) where
  toFun y := (innerₗ _ y).comp A
  map_add' y z := by ext; simp
  map_smul' a y := by ext; simp

theorem read_zero (A : V k →ₗ[ℝ] Space n) (p : Space n) :
    read A p = 0 ↔ ∀ x, inner ℝ (A x) p = 0 := by
  constructor
  · intro h x
    rw [real_inner_comm]
    exact LinearMap.congr_fun h x
  · intro h
    apply LinearMap.ext
    intro x
    change inner ℝ p (A x) = 0
    rw [real_inner_comm,h]

theorem coordinates_determine (A : V k →ₗ[ℝ] Space n) (p q : Space n) :
    read A p = read A q ↔
    ∀ j : Fin k, inner ℝ p (A (Pi.single j 1)) = inner ℝ q (A (Pi.single j 1)) := by
  constructor
  · intro h j
    exact LinearMap.congr_fun h _
  · intro h
    apply LinearMap.ext
    intro x
    have e : (∑ j : Fin k, x j • (Pi.single j (1:ℝ) : V k)) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← e,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun a : ℝ => x i • a) (h i)

theorem residual (A : V k →ₗ[ℝ] Space n) (u : Space n) {e : ℝ} (he0 : 0 ≤ e) :
    (∃ v, ‖u - A v‖ ≤ e) ↔
    ∀ p, read A p = 0 → |inner ℝ u p| ≤ e * ‖p‖ := by
  constructor
  · rintro ⟨v,hv⟩ p hp
    have hz := (read_zero A p).mp hp v
    have h := abs_real_inner_le_norm (u-A v) p
    rw [inner_sub_left,hz,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · intro h
    obtain ⟨w,⟨v,rfl⟩,p,hp,he⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range A) u
    have eq (a : V k) : inner ℝ (A a) p = 0 :=
      (Submodule.mem_orthogonal _ _).mp hp _ ⟨a,rfl⟩
    have b := h p ((read_zero A p).mpr eq)
    rw [he,inner_add_left,eq,zero_add,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at b
    refine ⟨v,?_⟩
    rw [he,add_sub_cancel_left]
    by_cases hz : p = 0
    · simpa [hz] using he0
    · exact le_of_mul_le_mul_right (by linarith : ‖p‖ * ‖p‖ ≤ e*‖p‖) (norm_pos_iff.mpr hz)

#print axioms parts
#print axioms coordinates_determine
#print axioms residual
end
end Passive.Sensor
