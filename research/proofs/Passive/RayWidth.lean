import Passive.RayBlaschke

namespace Passive.Ray.Pencil
noncomputable section
open Finset Real
variable {k : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {P : Pencil X Y} {a : Fin (k+1) → ℂ} {v : Fin (k+1) → Y →ₗ[ℂ] ℂ}
  {U V : Set ℂ} {C E L R : ℝ}

theorem dependence (w : Fin (k+1) → Fin k → ℂ) :
    ∃ (c : Fin (k+1) → ℂ) (i : Fin (k+1)), ∑ j, c j • w j = 0 ∧
    0 < ‖c i‖ ∧ ∀ j, ‖c j‖ ≤ ‖c i‖ := by
  have h : ¬ LinearIndependent ℂ w := by
    intro p
    have f := p.fintype_card_le_finrank
    simp at f
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,j,hj⟩ := h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun l => ‖c l‖) univ_nonempty
  exact ⟨c,i,hc,(norm_pos_iff.mpr hj).trans_le (hi j (mem_univ _)),fun l => hi l (mem_univ _)⟩

/-- An arbitrary common k-dimensional linear space may be used. The coordinates w
may have been selected by a nonlinear rule, separately for each node. -/
theorem Transfer.width (H : P.Transfer a U C E) (nv : P.normal a v)
    (hv : IsOpen V) (hu : closure U ⊆ V)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ V) (disk : ∀ z ∈ V, ‖ψ z‖ < 1)
    {u : Fin (k+1) → ℝ} (axis : ∀ i, ψ (a i) = u i)
    (rp : 0 < R) (radius : ∀ i, ∀ z ∈ V, ‖z-a i‖ ≤ R)
    (A : (Fin k → ℂ) →ₗ[ℂ] (Y →ₗ[ℂ] ℂ)) (w : Fin (k+1) → Fin k → ℂ)
    (lp : 0 ≤ L) (fit : ∀ i y, ‖v i y - A (w i) y‖ ≤ L*‖y‖) :
    ∃ i, ∏ j ∈ univ.erase i, |(u i-u j)/(1-u j*u i)| ≤
      R*(1+4*((k:ℝ)+1)*exp 1*C)*((k:ℝ)+1)*L := by
  obtain ⟨c,i,hc,p,b⟩ := dependence w
  have r (y : Y) : ‖combination c v y‖ ≤ ((k:ℝ)+1)*‖c i‖*L*‖y‖ := by
    have e : ∑ j, c j * A (w j) y = 0 := by
      have u := congrArg (fun t => A t y) hc
      simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        map_zero,LinearMap.zero_apply] using u
    have eq : combination c v y = ∑ j, c j*(v j y-A (w j) y) := by
      simp only [combination,mul_sub,sum_sub_distrib,e,sub_zero]
    rw [eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (k+1), ‖c i‖*(L*‖y‖) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (b j) (fit j y) (norm_nonneg _) p.le
      _ = _ := by simp;ring
  have q := H.lower (by omega) nv (by positivity : 0 ≤ ((k:ℝ)+1)*‖c i‖*L)
    r hv hu hd disk axis i rp (radius i)
  push_cast at q
  refine ⟨i,le_of_mul_le_mul_left ?_ p⟩
  linarith

#print axioms Transfer.width
end
end Passive.Ray.Pencil
