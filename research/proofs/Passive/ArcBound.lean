import Passive.DetBound
import Passive.ArcIntegral

namespace Passive.Arc
noncomputable section
open MeasureTheory Real Finset Sensor Principal Quantile
open scoped ComplexConjugate
variable {n d : ℕ} {a b : ℝ}

theorem empty_value (n : ℕ) (a b : ℝ) :
    mixed law (segment a b) unitCircle (∅ : Finset (Fin n)) = n.factorial := by
  let A : Matrix (Fin n) (Fin n) ℂ := 1
  have hx : Diagonal law A unitCircle (fun _ => 1) := by
    have hc : Continuous unitCircle := by unfold unitCircle; fun_prop
    refine ⟨fun j k => law_integrable (cont_feature _ hc j k),?_⟩
    intro j k
    have f (i : Fin n) (z : ℂ) : feature A i z = z ^ i.val := by
      simp [feature,A,Matrix.one_apply,ite_mul]
    simp_rw [f,circle_pair,Fin.val_inj]
    simp
  have eq := slots (L := fun _ => 1) hx hx (∅ : Finset (Fin n))
  simpa [A,assigned,Fintype.card_perm,mixed] using eq

theorem eval_circle (e : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) (θ : ℝ) :
    ‖feature (mat e) i (unitCircle θ)‖^2 ≤ 2*(n:ℝ) := by
  have norm : ‖unitCircle θ‖ = 1 := by simp [unitCircle,Complex.norm_exp]
  have h : ∑ j, (e i j)^2 = 1 := by
    have g := orthonormal_iff_ite.mp e.orthonormal i i
    rw [EuclideanSpace.inner_eq_star_dotProduct,if_pos rfl] at g
    simpa [dotProduct,pow_two] using g
  unfold feature
  apply (sum_bound _).trans
  simp only [mat,Matrix.of_apply,norm_mul,norm_pow,norm,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,h,Fintype.card_fin]
  linarith

theorem eval_segment (ab : a < b) (i : Fin (d+2)) (θ : ℝ) :
    ‖feature (mat (axes (symmetric (family (d+2) ab 0).cont))) i (segment a b θ)‖^2 ≤
      2*((d+2:ℕ):ℝ)*row d ab 0 i := by
  let M := family (d+2) ab 0
  let h := symmetric M.cont
  let e := axes h
  have act : gram M.cont (e i) = row d ab 0 i • e i := by
    rw [at_index ab 0 i.isLt]
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis (dim _) i
  have g := M.eval (by omega) (e i) (sample ab θ)
  rw [act,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,if_pos rfl,mul_one] at g
  have f : feature (mat e) i (segment a b θ) =
      ((inner ℝ (M.P (sample ab θ)) (e i)) : ℂ) := by
    change _ = ((inner ℝ (raw _ 0 (point a b θ)) (e i)) : ℂ)
    rw [raw_dot,raw_zero]
    simp [feature,mat,segment,geom]
  rw [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact g.trans (mul_le_mul_of_nonneg_right (by linarith) (row_pos _ _ _ _).le)

theorem peak_bound (ab : a < b) (S : Finset (Fin (d+2))) (t : Fin (d+2) → ℝ) :
    pairs (fun i => (if i ∈ S then segment a b else unitCircle) (t i)) ≤
      (d+2).factorial * (2*((d+2:ℕ):ℝ))^(d+2) * mixed law (segment a b) unitCircle S :=
  pair_bound (segment_diag ab) (circle_diag _) (eval_segment ab) (eval_circle _) S t

#print axioms empty_value
#print axioms peak_bound
end
end Passive.Arc
