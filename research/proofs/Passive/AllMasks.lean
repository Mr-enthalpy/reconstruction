import Passive.EveryMask

/-! Complete feasibility criterion, now allowing any number of coordinates.
The zero power, zero spectral parameter atom is admissible here. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Polynomial Boundary
variable {ι : Type} [Fintype ι] {i r : ι → ℕ} {l : List ℝ}

def containsMask (i r : ι → ℕ) (k : ℕ) :=
  ¬missing i r k ∧ (∃ a, i a = 0 ∧ r a = 0) ∧
    ∃ d, d%2 = 0 ∧ 4 ≤ d ∧ k+1 ≤ (positions r d).card

theorem zero_center (j : ℕ) : center 0 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [center,atom,p]
  | succ j =>
    obtain ⟨t,e⟩ : ∃ t, j+1-(j+1)/2 = t+1 := ⟨j+1-(j+1)/2-1,by omega⟩
    rw [center,atom,e]
    simp [p]

theorem all_masks (b : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (sep : distinct i r) :
    Sufficient l i r ↔ containsMask i r l.length := by
  constructor
  · intro h
    obtain ⟨first,out⟩ := required b nd k p sep h
    obtain ⟨c,st,z,e⟩ := dual _ _ _ _ _ (out 0 (by norm_num))
    have f (a : ι) : 2*i a+r a < 4*l.length+7 := by have := b a; omega
    rw [response i r c _ f] at e
    have nz : eval 0 (score i r c 0) ≠ 0 := by
      simpa [zero_center,mul_ite] using e
    obtain ⟨a,ha,_⟩ := low_place nz
    obtain ⟨t,u,ne,even,tz⟩ := pair (scores_parity i r c f st) (by omega) nz
    have s : safe l := fun v hv => ⟨(p v hv).1.le,by linarith [(p v hv).2]⟩
    have zero : 0 ∉ l := fun a => (lt_irrefl _) (p _ a).1
    refine ⟨first,⟨a,by omega,by omega⟩,t+2,by omega,by omega,many nd s k zero st ?_ tz⟩
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
    have eq (u : Nodes l) := z (j,u)
    simp only [response i r c _ f] at eq
    exact unmix (@point l) grid_inj (l.get j) _ (by simp [Nodes] :
      4*l.length+7 ≤ Fintype.card (Nodes l)) eq t u
  · rintro ⟨first,origin,d,even,low,count⟩
    exact contains_enough b nd p sep first origin even low count

#print axioms all_masks
end
end Passive.MomentSplit.Jet
