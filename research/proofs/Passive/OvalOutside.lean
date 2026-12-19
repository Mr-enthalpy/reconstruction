import Passive.OvalMonomial

namespace Passive.Ellipse
noncomputable section
open Sensor Boundary Real Finset Arc Exterior Principal Leak Polynomial
variable {n k : ℕ} {e z : ℝ}

theorem raw_exterior (lo : 0 ≤ e) (hi : e ≤ 1/64) (l : 0 ≤ z) (u : z ≤ 1+e) (j : ℕ) :
    |p e z (j+1)| + |p e z (j+1)-p e z j|/2 ≤ 3/2 := by
  induction j with
  | zero => norm_num [p]
  | succ j h =>
    let x := p e z (j+1)
    let y := p e z j
    have a : |z*x-e*y| ≤ |z-e| *|x| + e*|x-y| := by
      rw [show z*x-e*y=(z-e)*x+e*(x-y) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg lo]
    have b : |z*x-e*y-x| ≤ (1+e-z)*|x| + e*|x-y| := by
      rw [show z*x-e*y-x= -(1+e-z)*x+e*(x-y) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg lo]
    have c : |z-e| +(1+e-z)/2 ≤ 1 := by
      rcases le_total e z with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    rw [p]
    change |z*x-e*y| + |z*x-e*y-x|/2 ≤ _
    change |x| +|x-y|/2 ≤ _ at h
    linarith [mul_le_mul_of_nonneg_right c (abs_nonneg x),
      mul_le_mul_of_nonneg_right hi (abs_nonneg (x-y)),abs_nonneg (x-y)]

namespace Chart
variable (C : Chart n e)
include C

theorem side_bound (lo : 0 ≤ e) (hi : e ≤ 1/64) (l : 0 ≤ z) (u : z ≤ 1) (x : Space n) :
    |(poly n (C.change.symm x)).eval z| ≤ 2*n*‖x‖ := by
  rw [C.identity,raw_dot,show 2*(n:ℝ)*‖x‖ = n*(‖x‖*2) by ring]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_card_nsmul univ
    (fun i : Fin n => |x i * raw n e (-((1+e)*z)) i|) (‖x‖*2) (by
      intro i _
      dsimp only
      rw [abs_mul]
      apply mul_le_mul (by simpa using PiLp.norm_apply_le x i) _ (abs_nonneg _) (norm_nonneg _)
      change |p e (-(-((1+e)*z))) (i.val+1)| ≤ _
      rw [neg_neg]
      have a := raw_exterior lo hi (mul_nonneg (by positivity : 0 ≤ 1+e) l)
        (mul_le_of_le_one_right (by positivity) u) i.val
      exact le_trans (le_add_of_nonneg_right (by positivity)) (a.trans (by norm_num)))

theorem intersection {G : Space n →ₗ[ℝ] Space n} (h : G.IsSymmetric) (hk : k < n)
    (W : ℝ[X]) (hw : W.natDegree ≤ k) (nz : W ≠ 0) :
    ∃ (v : Space n) (p : ℝ[X]), v ≠ 0 ∧ p.natDegree < n-k ∧
      poly n (C.change.symm v) = W * p ∧ values h ⟨k,hk⟩ * ‖v‖^2 ≤ inner ℝ v (G v) := by
  let A := columns (axes h) hk
  let B := (Exterior.take n).comp ((LinearMap.mul ℝ ℝ[X] W).comp (encode (n-k)))
  let L : V (k+1) × V (n-k) →ₗ[ℝ] V n :=
    ((coords n).toLinearMap.comp (C.change.symm.toLinearMap.comp A)).coprod (-B)
  have fail : ¬ Function.Injective L := by
    intro inj
    have q := LinearMap.finrank_le_finrank_of_injective inj
    simp [V,Module.finrank_prod] at q
    omega
  rw [injective_iff_map_eq_zero] at fail
  push Not at fail
  obtain ⟨⟨x,y⟩,eq,ne⟩ := fail
  have a : coords n (C.change.symm (A x)) = Exterior.take n (W * encode (n-k) y) := sub_eq_zero.mp eq
  have d := Exterior.degree y (Nat.sub_pos_of_lt hk)
  have r : poly n (C.change.symm (A x)) = W * encode (n-k) y := by
    change encode n (coords n (C.change.symm (A x))) = _
    rw [a]
    exact recover (natDegree_mul_le.trans_lt (by omega))
  refine ⟨A x,_,?_,d,r,Exterior.top h hk x⟩
  intro z
  rw [z,map_zero,map_zero] at r
  have hy := (mul_eq_zero.mp r.symm).resolve_left nz
  have u : y = 0 := by rw [← readback y,hy,map_zero]
  have v : x = 0 := funext (Fintype.linearIndependent_iff.mp
    ((axes h).orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)) x z)
  exact ne (by simp [u,v])

#print axioms raw_exterior
#print axioms side_bound
#print axioms intersection
end Chart
end
end Passive.Ellipse
