import Passive.Variation

/-! Generalized Vandermonde interpolation at positive powers, from the
same sign argument as the cardinality bound. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Polynomial Matrix
variable {ι : Type} [Fintype ι] {l : List ℝ}

theorem fewer {f : ℝ[X]} (nd : l.Nodup) (p : ∀ v ∈ l, 0 < v)
    (z : ∀ v ∈ l, eval v f = 0) (b : f.support.card ≤ l.length) : f = 0 := by
  obtain ⟨g,rfl⟩ := simple nd z
  by_contra h
  have e : g ≠ 0 := by intro r; simp [r] at h
  have s : g.support.Nonempty := ⟨g.natDegree,mem_support_iff.mpr (mt leadingCoeff_eq_zero.mp e)⟩
  let m := g.support.min' s
  have f : Chain g 0 m := by
    refine .start (mem_support_iff.mp (min'_mem _ _)) ?_
    intro j hj
    by_contra q
    exact hj.not_ge (min'_le _ j (mem_support_iff.mpr q))
  obtain ⟨j,c⟩ := f.product l p
  have y := c.count.trans ((card_le_card (filter_subset _ _)).trans b)
  omega

def powers (n : ι → ℕ) (a : ι → ℝ) := ∑ j, C (a j) * X ^ n j

theorem interpolate (n : ι → ℕ) (inj : Function.Injective n) (len : Fintype.card ι = l.length)
    (nd : l.Nodup) (p : ∀ v ∈ l, 0 < v) (target : ℝ → ℝ) :
    ∃ a : ι → ℝ, ∀ v ∈ l, (∑ j, a j * v ^ n j) = target v := by
  classical
  let e := Fintype.equivOfCardEq (show Fintype.card ι = Fintype.card (Fin l.length) by simpa)
  let z := fun j => l.get (e j)
  let M : Matrix ι ι ℝ := Matrix.of fun j r => z j ^ n r
  have nodes (v) (hv : v ∈ l) : ∃ j, z j = v := by
    obtain ⟨i,h⟩ := List.mem_iff_get.mp hv
    exact ⟨e.symm i,by simpa [z]⟩
  have triv (a : ι → ℝ) (zero : M *ᵥ a = 0) : a = 0 := by
    have b : (powers n a).support ⊆ univ.image n := by
      intro j hj
      by_contra bad
      apply mem_support_iff.mp hj
      rw [powers,finset_sum_coeff]
      apply sum_eq_zero
      intro i _
      rw [coeff_C_mul_X_pow,if_neg]
      exact fun q => bad (mem_image.mpr ⟨i,mem_univ _,q.symm⟩)
    have van : powers n a = 0 := by
      refine fewer nd p ?_ ((card_le_card b).trans (card_image_le.trans (by rw [card_univ,len])))
      intro v hv
      obtain ⟨j,rfl⟩ := nodes v hv
      simp only [powers,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
      simpa only [mulVec,dotProduct,M,of_apply,mul_comm] using congrFun zero j
    ext i
    have u := congrArg (fun f : ℝ[X] => f.coeff (n i)) van
    simp only [powers,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero,inj.eq_iff,
      sum_ite_eq,mem_univ,if_true] at u
    exact u
  have h : Function.Injective M.mulVec := by
    intro a b q
    exact sub_eq_zero.mp (triv _ (by rw [mulVec_sub,q,sub_self]))
  obtain ⟨a,t⟩ := (mulVec_surjective_iff_isUnit.mpr
    (mulVec_injective_iff_isUnit.mp h)) (fun j => target (z j))
  refine ⟨a,?_⟩
  intro v hv
  obtain ⟨j,rfl⟩ := nodes v hv
  simpa only [mulVec,dotProduct,M,of_apply,mul_comm] using congrFun t j

#print axioms interpolate
end
end Passive.MomentSplit.Jet
