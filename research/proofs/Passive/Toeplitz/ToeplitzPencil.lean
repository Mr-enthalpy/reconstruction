import Passive.Toeplitz.ToeplitzInverse

namespace Passive.Toeplitz
noncomputable section
open Real Arc Ray MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ} {f g a : ℂ → ℂ} {M D : ℝ}

def source (d : ℕ) : Space (d+1) := EuclideanSpace.single 0 1

theorem source_norm (d : ℕ) : ‖source d‖ = 1 := by simp [source]

def pencil (p : Regular f) (q : Regular g) (d : ℕ) : Pencil (Space d) (Space (d+1)) :=
  ⟨op p d (d+1),op q d (d+1),source d⟩

def mix (f g : ℂ → ℂ) (z w : ℂ) := f w-z*g w
def down (a : ℂ → ℂ) (w : ℂ) := conj w*a w

theorem mixed (p : Regular f) (q : Regular g) (z : ℂ) : Regular (mix f g z) :=
  Continuous.sub p (continuous_const.mul q)

theorem shifted (p : Regular a) : Regular (down a) :=
  Continuous.mul (show Continuous (fun θ => conj (unitCircle θ)) by unfold unitCircle;fun_prop) p

theorem pencil_apply (p : Regular f) (q : Regular g) (z : ℂ) (x : Space d) :
    (pencil p q d).F x-z • (pencil p q d).G x = op (mixed p q z) d (d+1) x := by
  ext1 i
  change coeff f x i.val-z*coeff g x i.val = coeff (mix f g z) x i.val
  have h := integral_sub (coeff_int p x i.val) ((coeff_int q x i.val).const_mul z)
  rw [integral_const_mul] at h
  unfold coeff
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by dsimp [mix];ring

theorem submatrix (p : Regular a) (x : Space d) (i : Fin d) :
    op p d (d+1) x i.succ = op (shifted p) d d x i := by
  change coeff a x (i.val+1) = coeff (down a) x i.val
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by dsimp [down];rw [pow_succ,map_mul];ring

theorem inner_solve (p : Regular f) (q : Regular g) (z : ℂ)
    (mg : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ M)
    (ma : ∀ w, ‖w‖ = 1 → ‖mix f g z w‖ ≤ M)
    (inv : Inverse (op (shifted (mixed p q z)) d d) D) (dp : 0 ≤ D) :
    (pencil p q d).inner (1+M*D) z := by
  intro y
  let v : Space d := WithLp.toLp 2 (fun i => y i.succ)
  have h : ‖v‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ (fun i : Fin (d+1) => ‖y i‖^2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨x,e,b⟩ := inv v
  have mn := (norm_nonneg _).trans (mg _ norm_one)
  have r := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left h dp)) mn
  let w := op (mixed p q z) d (d+1) x
  refine ⟨y 0-w 0,x,?_,?_,?_⟩
  · rw [pencil_apply]
    change y = _ • source d + w
    ext1 i
    cases i using Fin.cases with
    | zero => simp [source,EuclideanSpace.single_apply]
    | succ i =>
      have u : w i.succ = y i.succ := by
        unfold w
        rw [submatrix,e];rfl
      simp [source,EuclideanSpace.single_apply,u]
  · apply (norm_sub_le _ _).trans
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (PiLp.norm_apply_le y _) ((PiLp.norm_apply_le w _).trans
      ((upper (mixed p q z) ma x _).trans r))
  · apply ((upper q mg x (d+1)).trans r).trans
    rw [add_mul,one_mul,mul_assoc]
    exact le_add_of_nonneg_left (norm_nonneg _)

#print axioms inner_solve
end
end Passive.Toeplitz
