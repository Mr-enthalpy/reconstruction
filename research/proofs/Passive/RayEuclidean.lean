import Passive.RayWidth

namespace Passive.Ray
noncomputable section
open Finset Real Leak
abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)
variable {d k : ℕ}

def row (d : ℕ) : V d →ₗ[ℝ] (Space d →ₗ[ℂ] ℂ) where
  toFun x := {
    toFun y := ∑ j, (x j:ℂ)*y j
    map_add' := by intro a b;simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro a b
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun j _ => by ring }
  map_add' := by intro a b;ext1 y;simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro a b
    ext1 y
    simp [Complex.real_smul,mul_sum,mul_assoc]

theorem row_le (x : V d) (y : Space d) : ‖row d x y‖ ≤ len x*‖y‖ := by
  change ‖∑ j, (x j:ℂ)*y j‖ ≤ _
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have t := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |x i|) (fun i => ‖y i‖)
  simp only [sq_abs,← EuclideanSpace.norm_sq_eq,Real.sqrt_sq (norm_nonneg y)] at t
  exact t

def extend (A : V k →ₗ[ℝ] V d) : (Fin k → ℂ) →ₗ[ℂ] (Space d →ₗ[ℂ] ℂ) where
  toFun w := ∑ i, w i • row d (A (Pi.basisFun ℝ (Fin k) i))
  map_add' := by intro a b;simp [add_smul,sum_add_distrib]
  map_smul' := by intro a b;simp [smul_sum,mul_smul]

theorem extend_real (A : V k →ₗ[ℝ] V d) (w : V k) :
    extend A (fun i => w i) = row d (A w) := by
  have e := congrArg (fun x => row d (A x)) ((Pi.basisFun ℝ (Fin k)).sum_repr w)
  simp only [Pi.basisFun_repr,map_sum,map_smul] at e
  rw [← e]
  ext1 y
  simp [extend,Complex.real_smul]

namespace Pencil
variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {P : Pencil X (Space d)} {a : Fin (k+1) → ℂ}
  {U W : Set ℂ} {C E R B D : ℝ}

theorem Transfer.euclidean (H : P.Transfer a U C E) (v : I → V d)
    (s : Fin (k+1) → I) (nv : P.normal a (fun i => row d (v (s i))))
    (hv : IsOpen W) (hu : closure U ⊆ W)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ W) (disk : ∀ z ∈ W, ‖ψ z‖ < 1)
    {u : Fin (k+1) → ℝ} (axis : ∀ i, ψ (a i) = u i)
    (rp : 0 < R) (radius : ∀ i, ∀ z ∈ W, ‖z-a i‖ ≤ R)
    (bp : 0 < B) (box : ∀ i, len (v (s i)) ≤ B)
    (diag : ∀ i, D ≤ ∏ j ∈ univ.erase i, |(u i-u j)/(1-u j*u i)|) :
    D ≤ R*(1+4*((k:ℝ)+1)*exp 1*C)*((k:ℝ)+1)*B*Leak.width k v := by
  have cp := H.cp
  apply fit_inf (by positivity)
  rintro r ⟨hr,A,h⟩
  choose w hw using h
  have f (i : Fin (k+1)) (y : Space d) :
      ‖row d (v (s i)) y-extend A (fun j => w (s i) j) y‖ ≤ r*B*‖y‖ := by
    rw [extend_real,← LinearMap.sub_apply,← map_sub]
    exact (row_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hw _).trans (mul_le_mul_of_nonneg_left (box i) hr)) (norm_nonneg _))
  obtain ⟨i,g⟩ := H.width nv hv hu hd disk axis rp radius (extend A)
    (fun i j => w (s i) j) (mul_nonneg hr bp.le) f
  exact (diag i).trans (g.trans_eq (by ring))

#print axioms Transfer.euclidean
end Pencil
end
end Passive.Ray
