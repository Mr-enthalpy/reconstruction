import Passive.EveryMask

/-! The exact coordinate minimum and all equality cases in theorem 37. -/
namespace Passive.MomentSplit.Jet
noncomputable section
variable {ι : Type} [Fintype ι] {i r : ι → ℕ} {l : List ℝ}

theorem classification (b : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (sep : distinct i r) (cnt : Fintype.card ι ≤ 5*l.length+6) :
    Sufficient l i r ↔ Fintype.card ι = 5*l.length+6 ∧ ∃ d, Layout i r l.length d := by
  constructor
  · intro h
    have t := minimum b nd k p sep h
    have a := cnt.antisymm t.1
    exact ⟨a,t.2 a⟩
  · rintro ⟨_,d,f⟩
    exact enough b nd p sep f

abbrev CompactMask (k : ℕ) := Fin (2*k+3) ⊕ Fin (2*k+2) ⊕ Fin (k+1)
def row (k : ℕ) : CompactMask k → ℕ := Sum.elim Fin.val (Sum.elim Fin.val Fin.val)
def offset (k : ℕ) : CompactMask k → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 4))

theorem attainment (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64) :
    Fintype.card (CompactMask l.length) = 5*l.length+6 ∧
    (∀ a, row l.length a + offset l.length a < 2*l.length+4) ∧
    distinct (row l.length) (offset l.length) ∧ Sufficient l (row l.length) (offset l.length) := by
  refine ⟨by simp [CompactMask];omega,?_,?_,?_⟩
  · rintro (j|j|j) <;> simp [row,offset] <;> omega
  · rintro (a|a|a) (b|b|b) <;> simp [row,offset,Fin.ext_iff]
  intro J K _ _ M N w y v W Y V e g same
  have s : safe l := fun u hu => ⟨(p u hu).1.le,by linarith [(p u hu).2]⟩
  have h : SameMask l.length M N := by
    constructor
    · intro j hj
      exact same (.inl ⟨j,by omega⟩)
    · intro j hj
      exact same (.inr (.inl ⟨j,by omega⟩))
    · intro j hj
      exact same (.inr (.inr ⟨j,by omega⟩))
  exact mask_identifies e.1 g.1 s k le_rfl h

#print axioms classification
#print axioms attainment
end
end Passive.MomentSplit.Jet
