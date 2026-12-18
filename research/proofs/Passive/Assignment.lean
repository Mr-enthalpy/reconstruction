import Passive.Spectral
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Sign

/-! The assignment sum for a fixed set of interval slots. -/
namespace Passive.Quantile
noncomputable section
open Finset Equiv Polynomial
variable {n : ℕ}

def assigned (L : ℕ → ℝ) (S : Finset (Fin n)) :=
  ∑ σ : Perm (Fin n), ∏ i ∈ S, L (σ i)

theorem same_slots (L : ℕ → ℝ) {S T : Finset (Fin n)} (h : S.card = T.card) :
    assigned L S = assigned L T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  unfold assigned
  rw [← Equiv.sum_comp (Equiv.mulRight e.extendSubtype)]
  apply sum_congr rfl
  intro σ _
  change (∏ i ∈ S, L ((σ * e.extendSubtype) i)) = _
  have p : ∀ i, e.extendSubtype i ∈ T ↔ i ∈ S := fun i =>
    ⟨fun ht => by_contra (fun hs => e.extendSubtype_not_mem i hs ht),e.extendSubtype_mem i⟩
  have q := Equiv.prod_comp e.extendSubtype (fun i => if i ∈ T then L (σ i) else 1)
  simpa only [p, Perm.mul_apply,prod_ite_mem,univ_inter] using q

theorem perm_coeff (L : ℕ → ℝ) (σ : Perm (Fin n)) (j : ℕ) :
    (generating L n).coeff j =
    ∑ S ∈ powersetCard j (univ : Finset (Fin n)), ∏ i ∈ S, L (σ i) := by
  unfold generating
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + C (L i) * X) n,
    ← Equiv.prod_comp σ (fun i => 1 + C (L i) * X)]
  simp_rw [add_comm (1 : ℝ[X])]
  rw [prod_add,finset_sum_coeff,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [prod_const_one,mul_one,prod_mul_distrib,← map_prod,prod_const,coeff_C_mul_X_pow]
  by_cases h : j = s.card
  · simp [h]
  · simp [h,Ne.symm h]

theorem assignment (L : ℕ → ℝ) (S : Finset (Fin n)) :
    (n.choose S.card : ℝ) * assigned L S =
    (n.factorial : ℝ) * (generating L n).coeff S.card := by
  calc
    _ = ∑ T ∈ powersetCard S.card (univ : Finset (Fin n)), assigned L T := by
      have h : ∀ T ∈ powersetCard S.card (univ : Finset (Fin n)), assigned L T = assigned L S :=
        fun _ ht => same_slots L (mem_powersetCard.mp ht).2
      rw [sum_congr rfl h]
      simp [card_powersetCard]
    _ = _ := by
      unfold assigned
      rw [sum_comm]
      simp_rw [← perm_coeff]
      simp [Fintype.card_perm]

#print axioms assignment
end
end Passive.Quantile
