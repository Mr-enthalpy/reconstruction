import Passive.SparseRoots

namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Polynomial
variable {ι : Type} [Fintype ι] {i r : ι → ℕ} {c : ι → ℝ} {k t m : ℕ}

def basic (i r : ι → ℕ) := univ.filter fun a => (0 < i a ∧ r a = 0) ∨ r a = 2

theorem basic_size (h : ¬ missing i r k) : 4*k+4 ≤ (basic i r).card := by
  classical
  let code := fun a => if r a = 0 then 2*(i a-1) else 2*i a+1
  have inc : range (4*k+4) ⊆ (basic i r).image code := by
    intro j hj
    have n := mem_range.mp hj
    by_cases e : j%2 = 0
    · have q : ∃ a, i a = j/2+1 ∧ r a = 0 := by
        by_contra! q
        exact h ⟨j/2,by omega,Or.inr q⟩
      obtain ⟨a,u,v⟩ := q
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨by omega,v⟩⟩,
        by simp only [code,if_pos v];omega⟩
    · have q : ∃ a, i a = j/2 ∧ r a = 2 := by
        by_contra! q
        exact h ⟨j/2,by omega,Or.inl q⟩
      obtain ⟨a,u,v⟩ := q
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,Or.inr v⟩,
        by simp only [code,if_neg (by omega : r a ≠ 0)];omega⟩
  simpa only [card_range] using (card_le_card inc).trans card_image_le

theorem room (h : ¬ missing i r k) (hi : 2 ≤ t)
    (b : k+1 ≤ (positions r (t+2)).card) (cnt : Fintype.card ι ≤ 5*k+6) :
    ∀ a b, a ∉ basic i r → r a ≠ t+2 → b ∉ basic i r → r b ≠ t+2 → a = b := by
  classical
  have dis : Disjoint (basic i r) (positions r (t+2)) := by
    apply disjoint_left.mpr
    intro a ha ra
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp ra).2
    omega
  have x := basic_size h
  have low : 5*k+5 ≤ ((basic i r) ∪ positions r (t+2)).card := by
    rw [card_union_of_disjoint dis]
    omega
  have q : ((basic i r) ∪ positions r (t+2))ᶜ.card ≤ 1 := by rw [card_compl]; omega
  intro a b ha ra hb rb
  exact card_le_one.mp q _ (by simp [positions,ha,ra]) _ (by simp [positions,hb,rb])

theorem pair {F : ℕ → ℝ[X]} (p : parity F m) (u : t < m) (nz : eval 0 (F t) ≠ 0) :
    ∃ j < m, j ≠ t ∧ j%2 = t%2 ∧ eval 0 (F j) ≠ 0 := by
  by_contra! bad
  have q := p (t%2) (by omega)
  rw [sum_eq_single_of_mem t (mem_range.mpr u),if_pos rfl] at q
  · contradiction
  intro j hj ne
  split
  · exact bad j (mem_range.mp hj) ne (by assumption)
  · rfl

theorem low_place (e : eval 0 (score i r c t) ≠ 0) :
    ∃ a, 2*i a+r a = t ∧ c a ≠ 0 := by
  by_contra! bad
  apply e
  rw [score_eval,zero_mul,sub_zero]
  apply sum_eq_zero
  intro a _
  split
  · exact bad _ (by assumption)
  · rfl

theorem no_singleton (h : stationary r c) {a : ι} (e : c a ≠ 0) :
    ∃ b, b ≠ a ∧ r b = r a := by
  classical
  by_contra! g
  have q := h (fun d => if d = r a then 1 else 0)
  rw [sum_eq_single_of_mem a (mem_univ _)] at q
  · exact e (by simpa using q)
  intro b _ ne
  simp [g b ne]

#print axioms basic_size
#print axioms room
end
end Passive.MomentSplit.Jet
