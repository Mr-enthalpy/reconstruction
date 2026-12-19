import Passive.OvalEdgeLow

namespace Passive.Ellipse.Segment
noncomputable section
open Polynomial Finset Sensor Principal Real Arc Exterior
variable {n k : ℕ} {e h : ℝ} (I : Segment e)

theorem edge_high (hh : 0 ≤ h) (hu : h < 1) (hk : k < n) :
    √((family n I.ab e).eigen hk)/2 ≤
      4*(n:ℝ)^3 * exp (((n-k:ℕ):ℝ)*Exterior.rate h 1 1 - k*Exterior.rate I.left I.right h) := by
  obtain ⟨C⟩ := chart_exists n I.low.lo
  let M := family n I.ab e
  let L : ℝ := M.eigen hk
  let W := Exterior.wall I.left I.right k
  have nz : W ≠ 0 := by
    intro z
    have q := wall_big I.left_nn I.sep_edge hh le_rfl k
    rw [show Exterior.wall I.left I.right k = 0 from z,eval_zero] at q
    exact (not_lt_of_ge q) (by positivity)
  obtain ⟨v,p,ne,d,a,large⟩ := C.intersection (symmetric M.cont) hk W (deg _ _ _) nz
  let R := 4*(n:ℝ)*‖v‖ / exp (k*Exterior.rate I.left I.right h)
  have bd (z : ℝ) (hz : z ∈ Set.Icc h 1) : |p.eval z| ≤ R := by
    have w := wall_big I.left_nn I.sep_edge hh hz.1 k
    have u := C.side_bound I.low.lo I.low.hi (hh.trans hz.1) hz.2 v
    rw [a,eval_mul,abs_mul] at u
    have q := (mul_le_mul_of_nonneg_right (w.trans (le_abs_self _))
      (abs_nonneg (p.eval z))).trans u
    unfold R
    unfold W at u
    rw [le_div_iff₀ (exp_pos _)]
    linarith
  let m : ℝ := (n-k:ℕ)
  let G := exp (m*Exterior.rate h 1 1)
  let r := m*(m*(2*R*G))
  have mean := M.mean v r (by
    intro t
    let z := -(t.val/(1+e))
    have eq : -((1+e)*z) = t.val := by
      simp [z,mul_div_cancel₀ _ I.denom.ne']
    have l : I.left ≤ t.val/(1+e) := div_le_div_of_nonneg_right t.property.1 I.denom.le
    have u : t.val/(1+e) ≤ I.right := div_le_div_of_nonneg_right t.property.2 I.denom.le
    have id := C.identity v z
    rw [eq,a,eval_mul] at id
    change |inner ℝ (Arc.raw n e t.val) v| ≤ _
    rw [← id,abs_mul]
    have w := wall_small I.sep_edge k (show z ∈ Set.Icc (-I.right) (-I.left) from
      ⟨neg_le_neg u,neg_le_neg l⟩)
    apply (mul_le_of_le_one_left (abs_nonneg _) w).trans
    exact extrapolate hh hu d bd (by
      rw [show z = _ from rfl,abs_neg,abs_of_nonneg (I.left_nn.trans l)]
      exact u.trans I.right_le))
  have mn : 0 ≤ m := by unfold m; positivity
  have gn : 0 < G := exp_pos _
  have rn : 0 ≤ R := by unfold R; positivity
  have non : 0 ≤ r := by unfold r; positivity
  have lim : √L*‖v‖ ≤ r := by
    rw [← sq_le_sq₀ (by positivity) non,mul_pow,sq_sqrt (Arc.positive I.ab e hk).le]
    exact large.trans mean
  have le : m ≤ n := by unfold m; exact_mod_cast Nat.sub_le n k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  calc
    _ ≤ r/2 := by change √L/2*‖v‖ ≤ _; linarith
    _ ≤ (n:ℝ)*((n:ℝ)*(2*R*G))/2 := by unfold r; gcongr
    _ = _ := by
      unfold R G m
      rw [exp_sub]
      ring

#print axioms edge_high
end
end Passive.Ellipse.Segment
