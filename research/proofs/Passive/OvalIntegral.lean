import Passive.OvalGram

namespace Passive.Oval
noncomputable section
open Arc MeasureTheory Real Finset Principal Sensor Quantile
open scoped ComplexConjugate
variable {n d j : ℕ} {a b : ℝ}

theorem linear (ab : a < b) (η : ℝ) (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (i : Fin n) (θ : ℝ) :
    feature (rotated η e) i (Arc.segment a b θ) =
      ↑(inner ℝ ((model n ab η).P (sample ab θ)) (e i)) := by
  rw [combine]
  change _ = ((inner ℝ (rays n η (point a b θ)) (e i)) : ℂ)
  simp [feature,lift_apply,Arc.segment,EuclideanSpace.inner_eq_star_dotProduct,
    rays,Matrix.mulVec,dotProduct,raw_zero,geom]

theorem segment_orthogonal (ab : a < b) (η : ℝ) :
    Diagonal law (rotated η (basis d ab η)) (Arc.segment a b) (fun i => spectrum d ab η i) := by
  let M := model (d+2) ab η
  let e := basis d ab η
  have hc : Continuous (Arc.segment a b) := by unfold Arc.segment point; fun_prop
  refine ⟨fun j k => law_integrable (cont_feature _ hc j k),?_⟩
  intro j k
  change (∫ θ, feature (rotated η e) j (Arc.segment a b θ) *
    conj (feature (rotated η e) k (Arc.segment a b θ)) ∂law) = _
  simp_rw [linear ab,Complex.conj_ofReal,← Complex.ofReal_mul]
  rw [integral_complex_ofReal,law_avg,← test M.cont (e k) (e j)]
  have act : gram M.cont (e j) = spectrum d ab η j • e j := action ab η j
  rw [act,real_inner_smul_right,real_inner_comm,orthonormal_iff_ite.mp e.orthonormal]
  split <;> simp

def ratio (a b η : ℝ) (n j : ℕ) :=
  mixed law (Arc.segment a b) (curve η) (initial n j) /
    mixed law (Arc.segment a b) (curve η) (∅ : Finset (Fin n))

theorem equation8_oval (ab : a < b) (η : ℝ) (hj : j ≤ d+2) :
    (generating (spectrum d ab η) (d+2)).coeff j =
      ((d+2).choose j : ℝ) * ratio a b η (d+2) j := by
  have q := (eight (segment_orthogonal (d := d) ab η) (rotated_diag _ _) (initial (d+2) j)).2
  have len : (initial (d+2) j).card = j := by simp [initial,min_eq_left hj]
  rw [len] at q
  exact q

theorem eval_inner (ab : a < b) (η : ℝ) (i : Fin (d+2)) (θ : ℝ) :
    ‖feature (rotated η (basis d ab η)) i (Arc.segment a b θ)‖^2 ≤
      2*((d+2:ℕ):ℝ)*spectrum d ab η i := by
  have g := (model (d+2) ab η).eval (by omega) (basis d ab η i) (sample ab θ)
  rw [action,real_inner_smul_right,orthonormal_iff_ite.mp (basis d ab η).orthonormal,
    if_pos rfl,mul_one] at g
  rw [linear ab,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact g.trans (mul_le_mul_of_nonneg_right (by linarith) (pos_spectrum _ _ _ _).le)

theorem peak_bound_oval (ab : a < b) (η : ℝ) (S : Finset (Fin (d+2))) (t : Fin (d+2) → ℝ) :
    pairs (fun i => (if i ∈ S then Arc.segment a b else curve η) (t i)) ≤
      (d+2).factorial * (2*((d+2:ℕ):ℝ))^(d+2) * mixed law (Arc.segment a b) (curve η) S :=
  pair_bound (segment_orthogonal ab η) (rotated_diag _ _) (eval_inner ab η) (eval_boundary _ _) S t

#print axioms segment_orthogonal
#print axioms equation8_oval
#print axioms peak_bound_oval
end
end Passive.Oval
