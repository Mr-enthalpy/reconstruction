import Passive.RayRelative
import Passive.PhaseChart

namespace Passive.Ray
noncomputable section
open Finset Real
variable {n : ℕ} {U V : Set ℂ} {a : Fin n → ℂ}

theorem residue (ho : IsOpen U) (hb : Bornology.IsBounded U) (hv : IsOpen V)
    (hu : closure U ⊆ V) (ha : ∀ i, a i ∈ U)
    (B : Fin n → ℂ → ℂ) (hd : ∀ i, DifferentiableOn ℂ (B i) V)
    (zero : ∀ i, B i (a i) = 0) (cap : ∀ i, ∀ z ∈ V, ‖B i z‖ ≤ 1)
    {c : Fin n → ℂ} {M : ℝ} (b : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M) (i : Fin n) :
    ‖c i‖ * ‖deriv (B i) (a i)‖ * ∏ j ∈ univ.erase i, ‖B j (a i)‖ ≤ M := by
  let f (z : ℂ) := ∑ j, c j * dslope (B j) (a j) z *
    ∏ l ∈ univ.erase j, B l z
  have d : DifferentiableOn ℂ f V := by
    apply DifferentiableOn.fun_sum
    intro j _
    have w := (Complex.differentiableOn_dslope
      (hv.mem_nhds (hu (subset_closure (ha j))))).mpr (hd j)
    apply ((differentiableOn_const (c := c j)).mul w).mul
    rw [show (fun y => ∏ l ∈ univ.erase j, B l y) = ∏ l ∈ univ.erase j, B l from
      funext fun y => (Finset.prod_apply _ _ _).symm]
    exact DifferentiableOn.finset_prod fun l _ => hd l
  have h : ∀ z ∈ frontier U, ‖f z‖ ≤ M := by
    intro z hz
    have eq : f z = kernel a c z * ∏ j, B j z := by
      unfold f kernel
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro j _
      have u : z ≠ a j := fun e => hz.2 (by rw [ho.interior_eq,e]; exact ha j)
      rw [dslope_of_ne _ u,slope_def_field,zero,sub_zero,← mul_prod_erase _ _ (mem_univ j)]
      ring
    rw [eq,norm_mul,norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun j _ => cap j z (hu hz.1)))).trans (b z hz)
  have r := Complex.norm_le_of_forall_mem_frontier_norm_le hb
    ⟨d.mono (Set.Subset.trans subset_closure hu),d.continuousOn.mono hu⟩ h
    (subset_closure (ha i))
  unfold f at r
  rw [sum_eq_single_of_mem i (mem_univ i),dslope_same,norm_mul,norm_mul,norm_prod] at r
  · exact r
  · intro j _ ne
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,mem_univ i⟩) (zero i),mul_zero]

theorem extract (ho : IsOpen U) (hb : Bornology.IsBounded U) (hv : IsOpen V)
    (hu : closure U ⊆ V) (ha : ∀ i, a i ∈ U)
    (B : Fin n → ℂ → ℂ) (hd : ∀ i, DifferentiableOn ℂ (B i) V)
    (zero : ∀ i, B i (a i) = 0) (cap : ∀ i, ∀ z ∈ V, ‖B i z‖ ≤ 1)
    {c : Fin n → ℂ} {M R : ℝ} (b : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M)
    (i : Fin n) (rp : 0 < R) (radius : ∀ z ∈ V, ‖z-a i‖ ≤ R) :
    ‖c i‖ * ∏ j ∈ univ.erase i, ‖B j (a i)‖ ≤ R*M := by
  let f (z : ℂ) := (z-a i)/(R:ℂ)
  have d (z : ℂ) : HasDerivAt f (1/(R:ℂ)) z :=
    ((hasDerivAt_id' z).sub_const _).div_const _
  let g (j : Fin n) := if j = i then f else B j
  have gd (j : Fin n) : DifferentiableOn ℂ (g j) V := by
    unfold g
    split
    · exact (show Differentiable ℂ f from fun z => (d z).differentiableAt).differentiableOn
    · exact hd j
  have gz (j : Fin n) : g j (a j) = 0 := by
    by_cases e : j = i <;> simp [g,e,f,zero]
  have gc (j : Fin n) (z : ℂ) (hz : z ∈ V) : ‖g j z‖ ≤ 1 := by
    unfold g
    split
    · unfold f
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,div_le_iff₀ rp,one_mul]
      exact radius z hz
    · exact cap j z hz
  have q := residue ho hb hv hu ha g gd gz gc b i
  have eq : ∏ j ∈ univ.erase i, ‖g j (a i)‖ = ∏ j ∈ univ.erase i, ‖B j (a i)‖ := by
    exact prod_congr rfl fun j h => by rw [show g j = B j from if_neg (mem_erase.mp h).1]
  rw [eq,show g i = f from if_pos rfl,(d _).deriv,norm_div,norm_one,Complex.norm_real,
    Real.norm_of_nonneg rp.le] at q
  rw [mul_comm R,← div_le_iff₀ rp]
  convert q using 1
  ring

#print axioms extract
#print axioms residue
end
end Passive.Ray
