import Passive.Places

/-! Counting the non-mandatory entries by their lag. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset
variable {ι : Type} [Fintype ι] {i r : ι → ℕ} {c : ι → ℝ} {k t m : ℕ}

structure Layout (i r : ι → ℕ) (k d : ℕ) : Prop where
  first : ¬missing i r k
  origin : ∃ a, i a = 0 ∧ r a = 0
  even : d%2 = 0
  low : 4 ≤ d
  high : d ≤ k+3
  count : (positions r d).card = k+1
  only : ∀ a, a ∈ basic i r ∨ r a = d ∨ (i a = 0 ∧ r a = 0)

theorem capacity (sep : distinct i r) (b : ∀ a, i a+r a < 2*k+4)
    (wide : k+1 ≤ (positions r t).card) : t ≤ k+3 := by
  have cap : (positions r t).card ≤ (range (2*k+4-t)).card := by
    apply card_le_card_of_injOn i
    · intro a ha
      have q := (mem_filter.mp ha).2
      exact mem_range.mpr (by have := b a; omega)
    intro a ha y hy e
    exact sep _ _ e ((mem_filter.mp ha).2.trans (mem_filter.mp hy).2.symm)
  rw [card_range] at cap
  omega

theorem with_origin (first : ¬missing i r k) (hi : 2 ≤ t)
    {a : ι} (x : i a = 0) (y : r a = 0) :
    4*k+4+(positions r (t+2)).card+1 ≤ Fintype.card ι := by
  classical
  have dis : Disjoint (basic i r) (positions r (t+2)) := by
    apply disjoint_left.mpr
    intro u h g
    have := (mem_filter.mp h).2
    have := (mem_filter.mp g).2
    omega
  have out : a ∉ basic i r ∪ positions r (t+2) := by simp [basic,positions,x,y]
  have h := card_le_univ (insert a (basic i r ∪ positions r (t+2)))
  rw [card_insert_of_notMem out,card_union_of_disjoint dis] at h
  have := basic_size first
  omega

theorem classify (first : ¬missing i r k) (sep : distinct i r)
    (b : ∀ a, i a+r a < 2*k+4) (cnt : Fintype.card ι ≤ 5*k+6)
    (pos : 1 ≤ k) (st : stationary r c) (par : parity (score i r c) m)
    (wide : ∀ s < m, 2 ≤ s → eval 0 (score i r c s) ≠ 0 →
      k+1 ≤ (positions r (s+2)).card)
    (hi : 2 ≤ t) (u : t < m) (nz : eval 0 (score i r c t) ≠ 0) :
    Fintype.card ι = 5*k+6 ∧ Layout i r k (t+2) := by
  classical
  have w := wide _ u hi nz
  have one := room first hi w cnt
  obtain ⟨j,v,ne,pr,z⟩ := pair par u nz
  have small : j < 2 := by
    by_contra! g
    have upper : (positions r (j+2)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha y hy
      have h := (mem_filter.mp ha).2
      have e := (mem_filter.mp hy).2
      exact one a y (by simp [basic,h];omega) (by omega) (by simp [basic,e];omega) (by omega)
    have := wide _ v g z
    omega
  obtain ⟨a,eq,val⟩ := low_place z
  have out : a ∉ basic i r := by simp only [basic,mem_filter]; omega
  have x : i a = 0 := by omega
  have y : r a = 0 := by
    by_contra h
    obtain ⟨a',na,h'⟩ := no_singleton st val
    exact na (one a' a (by simp only [basic,mem_filter]; omega) (by omega) out (by omega))
  have g := with_origin first hi x y
  refine ⟨by omega,first,⟨a,x,y⟩,by omega,by omega,capacity sep b w,by omega,?_⟩
  intro a'
  by_cases h : a' ∈ basic i r
  · exact Or.inl h
  by_cases h' : r a' = t+2
  · exact Or.inr (Or.inl h')
  rw [one a' a h h' out (by omega)]
  exact Or.inr (Or.inr ⟨x,y⟩)

#print axioms classify
end
end Passive.MomentSplit.Jet
