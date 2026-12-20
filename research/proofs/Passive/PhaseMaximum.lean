import Mathlib.Analysis.Complex.AbsMax

/-! A weighted maximum principle. The holomorphic factor need not extend
to the boundary. Only its majorant must be continuous there. -/
namespace Passive.Aperture
open Set Topology Metric

theorem weighted_maximum {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g U)
    {m : ℂ → ℝ} (hm : Continuous m) {C : ℝ}
    (major : ∀ z ∈ U, ‖z‖*‖g z‖ ≤ m z)
    (edge : ∀ z ∈ frontier U, m z ≤ ‖z‖*C)
    (zero : (0:ℂ) ∈ U) {x : ℂ} (hx : x ∈ U) : ‖g x‖ ≤ C := by
  by_contra! bad
  obtain ⟨c,hc,hx'⟩ := exists_between bad
  let V := U ∩ {z | c < ‖g z‖}
  have sub : V ⊆ U := inter_subset_left
  have h : closure V ⊆ U := by
    have bar : closure V ⊆ {z | ‖z‖*c ≤ m z} := by
      apply closure_minimal _ (isClosed_le (continuous_norm.mul continuous_const) hm)
      exact fun z hz => (mul_le_mul_of_nonneg_left (le_of_lt hz.2)
        (norm_nonneg z)).trans (major z hz.1)
    intro z hz
    by_contra u
    have f : z ∈ frontier U := ⟨closure_mono sub hz,fun a => u (interior_subset a)⟩
    have p : 0 < ‖z‖ := norm_pos_iff.mpr fun e => u (e.symm ▸ zero)
    exact (mul_lt_mul_of_pos_left hc p).not_ge (le_trans (bar hz) (edge z f))
  have b : ∀ z ∈ frontier V, ‖g z‖ ≤ c := by
    intro z hz
    have zu := h hz.1
    by_contra! v
    apply hz.2
    rw [mem_interior_iff_mem_nhds]
    exact Filter.inter_mem (ho.mem_nhds zu)
      ((hd.continuousOn.continuousAt (ho.mem_nhds zu)).norm (Ioi_mem_nhds v))
  exact hx'.not_ge (Complex.norm_le_of_forall_mem_frontier_norm_le (hb.subset sub)
    ⟨hd.mono sub,hd.continuousOn.mono h⟩ b (subset_closure (show x ∈ V from ⟨hx,hx'⟩)))

#print axioms weighted_maximum
end Passive.Aperture
