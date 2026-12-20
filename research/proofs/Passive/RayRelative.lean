import Passive.RayPencil

namespace Passive.Ray.Pencil
noncomputable section
open Finset Real
variable {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {P : Pencil X Y} {a c : Fin n → ℂ} {v : Fin n → Y →ₗ[ℂ] ℂ}
  {U : Set ℂ} {C E L : ℝ}

structure Transfer (P : Pencil X Y) (a : Fin n → ℂ) (U : Set ℂ) (C E : ℝ) : Prop where
  opened : IsOpen U
  bounded : Bornology.IsBounded U
  inside : ∀ i, a i ∈ U
  cp : 0 ≤ C
  ep : 0 ≤ E
  small : 2*n*exp 1*C*E ≤ 1/2
  solve : ∀ z ∈ frontier U, P.inner C z
  tests : ∀ x ∈ frontier U, ∃ h : ℂ, h ≠ 0 ∧
    (∀ i, ‖h‖*(n:ℝ)^3 < ‖x-a i‖) ∧
    ∀ j ∈ Icc 1 n, sample x h j ∉ U ∧ P.outer C E (sample x h j)

theorem Transfer.boundary (H : P.Transfer a U C E) (hn : 0 < n) (nv : P.normal a v)
    (lp : 0 ≤ L) (r : ∀ y, ‖combination c v y‖ ≤ L*‖y‖)
    (z : ℂ) (hz : z ∈ frontier U) :
    ‖kernel a c z‖ ≤ (1+4*n*exp 1*C)*L := by
  have hd : DifferentiableOn ℂ (kernel a c) (frontier U) := by
    unfold kernel
    apply DifferentiableOn.fun_sum
    intro i _
    exact (differentiableOn_const (c := c i)).div (differentiableOn_id.sub_const (a i))
      (fun w hw => sub_ne_zero.mpr fun e => hw.2 (by rw [H.opened.interior_eq,e];exact H.inside i))
  have k := H.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨x,hx,q⟩ := k.exists_isMaxOn ⟨z,hz⟩ hd.continuousOn.norm
  obtain ⟨h,p,b,u⟩ := H.tests x hx
  let M := ‖kernel a c x‖
  have m : 0 ≤ M := norm_nonneg _
  have f : ∀ w ∈ frontier U, ‖kernel a c w‖ ≤ M := fun _ e => q e
  have cp := H.cp
  have ep := H.ep
  have i := relative a c hn p (by positivity : 0 ≤ C*(M+L)*E + L*C) b fun j hj =>
    estimate H.opened H.inside nv cp m lp H.solve r f (u j hj).1 (u j hj).2
  apply (f z hz).trans
  change M ≤ _ at i
  linarith [mul_le_mul_of_nonneg_right H.small (add_nonneg m lp)]

#print axioms Transfer.boundary
end
end Passive.Ray.Pencil
