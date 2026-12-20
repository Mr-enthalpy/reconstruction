import Passive.RayPolynomial
import Mathlib.Analysis.Complex.AbsMax

namespace Passive.Ray
noncomputable section
open Finset Metric
variable {n : ℕ} {U : Set ℂ} {a : Fin n → ℂ}

theorem exterior (ho : IsOpen U) (inside : ∀ i, a i ∈ U) {c : Fin n → ℂ} {M : ℝ}
    (mp : 0 ≤ M) (b : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M)
    {x : ℂ} (hx : x ∉ U) : ‖kernel a c x‖ ≤ M := by
  by_cases e : x ∈ closure U
  · exact b x ⟨e,fun h => hx (interior_subset h)⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro m hp
  have p := mp.trans_lt hp
  let A := ∑ i, ‖a i‖
  let B := ∑ i, ‖c i‖
  let t := 1+B/m
  let R := A+t+‖x‖
  have an : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  have bn : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  have tp : 0 < t := by unfold t;positivity
  let V := (closure U)ᶜ ∩ ball 0 R
  have h : closure V ⊆ Uᶜ := closure_minimal
    (fun z hz u => hz.1 (subset_closure u)) ho.isClosed_compl
  have hd : DifferentiableOn ℂ (kernel a c) (closure V) := by
    unfold kernel
    apply DifferentiableOn.fun_sum
    intro i _
    exact (differentiableOn_const (c := c i)).div (differentiableOn_id.sub_const (a i))
      (fun z hz => sub_ne_zero.mpr fun q => h hz (by rw [q];exact inside i))
  have g : ∀ z ∈ frontier V, ‖kernel a c z‖ ≤ m := by
    intro z hz
    rcases frontier_inter_subset _ _ hz with r|r
    · have y := r.1
      rw [frontier_compl] at y
      exact (b z (frontier_closure_subset y)).trans hp.le
    · have y := frontier_ball_subset_sphere r.2
      rw [mem_sphere,dist_zero_right] at y
      have w : B/t ≤ m := by
        rw [div_le_iff₀ tp]
        unfold t
        rw [mul_add,mul_div_cancel₀ _ p.ne']
        linarith
      apply (norm_sum_le _ _).trans
      apply le_trans _ w
      unfold B
      rw [sum_div]
      apply sum_le_sum
      intro i _
      rw [norm_div]
      have ai : ‖a i‖ ≤ A := single_le_sum (f := fun j => ‖a j‖)
        (fun _ _ => norm_nonneg _) (mem_univ i)
      apply div_le_div_of_nonneg_left (norm_nonneg _) tp
      unfold R at y
      linarith [norm_sub_norm_le z (a i),norm_nonneg x]
  have v : x ∈ V := by
    refine ⟨e,?_⟩
    rw [mem_ball,dist_zero_right]
    unfold R
    linarith
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show V ⊆ ball 0 R from Set.inter_subset_right))
    ⟨hd.mono subset_closure,hd.continuousOn⟩ g (subset_closure v)

#print axioms exterior
end
end Passive.Ray
