import Passive.RayResidue

namespace Passive.Ray
noncomputable section
open Finset Real
variable {n : ℕ} {U V : Set ℂ} {a : Fin n → ℂ}

def factor (u : ℝ) (w : ℂ) := (w-u)/(1-u*w)

theorem smaller {u : ℝ} {w : ℂ} (hu : |u| < 1) (hw : ‖w‖ < 1) :
    ‖w-u‖ < ‖1-u*w‖ := by
  have e : ‖1-u*w‖^2-‖w-u‖^2 = (1-u^2)*(1-‖w‖^2) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq (w-u),Complex.normSq_sub,
      Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq w]
    simp [Complex.mul_re]
    ring
  have p : 0 < 1-u^2 := by nlinarith [sq_abs u,abs_nonneg u]
  have q : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  nlinarith [mul_pos p q,norm_nonneg (1-u*w)]

theorem product_bound (ho : IsOpen U) (hb : Bornology.IsBounded U) (hv : IsOpen V)
    (hu : closure U ⊆ V) (ha : ∀ i, a i ∈ U)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ V) (disk : ∀ z ∈ V, ‖ψ z‖ < 1)
    {u : Fin n → ℝ} (axis : ∀ i, ψ (a i) = u i)
    {c : Fin n → ℂ} {M R : ℝ} (b : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M)
    (i : Fin n) (rp : 0 < R) (radius : ∀ z ∈ V, ‖z-a i‖ ≤ R) :
    ‖c i‖ * ∏ j ∈ univ.erase i, |(u i-u j)/(1-u j*u i)| ≤ R*M := by
  let B j z := factor (u j) (ψ z)
  have p (j : Fin n) : |u j| < 1 := by
    simpa only [axis,Complex.norm_real,Real.norm_eq_abs] using disk _ (hu (subset_closure (ha j)))
  have l (j : Fin n) (z : ℂ) (hz : z ∈ V) : 0 < ‖1-u j*ψ z‖ :=
    (norm_nonneg _).trans_lt (smaller (p j) (disk z hz))
  have d (j : Fin n) : DifferentiableOn ℂ (B j) V := by
    exact (hd.sub_const _).div ((differentiableOn_const (c := (1:ℂ))).sub (hd.const_mul _))
      (fun z hz => norm_pos_iff.mp (l j z hz))
  have zero (j : Fin n) : B j (a j) = 0 := by simp [B,factor,axis]
  have cap (j : Fin n) (z : ℂ) (hz : z ∈ V) : ‖B j z‖ ≤ 1 := by
    unfold B factor
    rw [norm_div,div_le_iff₀ (l j z hz),one_mul]
    exact (smaller (p j) (disk z hz)).le
  have eq (j : Fin n) : ‖B j (a i)‖ = |(u i-u j)/(1-u j*u i)| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simp only [B,factor,axis,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_one]
  simpa only [eq] using extract ho hb hv hu ha B d zero cap b i rp radius

namespace Pencil
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {P : Pencil X Y} {c : Fin n → ℂ} {v : Fin n → Y →ₗ[ℂ] ℂ} {C E L R : ℝ}

theorem Transfer.lower (H : P.Transfer a U C E) (hn : 0 < n) (nv : P.normal a v)
    (lp : 0 ≤ L) (r : ∀ y, ‖combination c v y‖ ≤ L*‖y‖)
    (hv : IsOpen V) (hu : closure U ⊆ V)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ V) (disk : ∀ z ∈ V, ‖ψ z‖ < 1)
    {u : Fin n → ℝ} (axis : ∀ i, ψ (a i) = u i)
    (i : Fin n) (rp : 0 < R) (radius : ∀ z ∈ V, ‖z-a i‖ ≤ R) :
    ‖c i‖ * ∏ j ∈ univ.erase i, |(u i-u j)/(1-u j*u i)| ≤ R*((1+4*n*exp 1*C)*L) :=
  product_bound H.opened H.bounded hv hu H.inside hd disk axis
    (H.boundary hn nv lp r) i rp radius

#print axioms Transfer.lower
end Pencil
end
end Passive.Ray
