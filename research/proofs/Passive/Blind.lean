import Passive.Hidden

/-! A concrete grid strictly inside the modelled physical intervals. -/
namespace Passive.MomentSplit.Jet
noncomputable section

abbrev Nodes (l : List ℝ) := Fin (4*l.length+7)
abbrev Sites (l : List ℝ) := Fin l.length × Nodes l
def point {l : List ℝ} (j : Nodes l) := -((j.val:ℝ)+1)/(16*((l.length:ℝ)+2))

theorem grid {l : List ℝ} (j : Nodes l) : -1/4 < point j ∧ point j < 0 := by
  have n : (j.val:ℝ) < 4*(l.length:ℝ)+7 := by exact_mod_cast j.isLt
  have h : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  have k : 0 < 16*((l.length:ℝ)+2) := by positivity
  rw [point,lt_div_iff₀ k,div_lt_iff₀ k]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) l.length]

theorem grid_inj {l : List ℝ} : Function.Injective (@point l) := by
  intro a b h
  unfold point at h
  have d : 16*((l.length:ℝ)+2) ≠ 0 := by positivity
  have e := (div_left_inj' d).mp h
  apply Fin.ext
  have q : (a.val:ℝ) = b.val := by linarith
  exact_mod_cast q

theorem blind {ι : Type} [Fintype ι] {i r : ι → ℕ} {l : List ℝ}
    (b : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (sep : distinct i r) (cut : missing i r l.length) :
    ∃ (M N : Table) (w : Sites l → ℝ) (W Z X : Mix (Sites l) → ℝ),
      Ensemble (2*l.length+4) M w (fun j => point j.2) (fun j => l.get j.1) ∧
      Ensemble (2*l.length+4) N W Z X ∧ (∀ j, X j ≤ 1/64) ∧
      (∑ j, w j) = 1 ∧ (1/2 ≤ ∑ j, W j) ∧ ((∑ j, W j) ≤ 2) ∧
      supported w (fun j => l.get j.1) l ∧ ¬supported W X l ∧
      ∀ a, M (i a) (i a+r a) = N (i a) (i a+r a) := by
  let w := fun _ : Sites l => (Fintype.card (Sites l) : ℝ)⁻¹
  haveI : Nonempty (Sites l) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have nc : 0 < (Fintype.card (Sites l) : ℝ) := by exact_mod_cast Fintype.card_pos
  have pos (j) : 0 < w j := inv_pos.mpr nc
  have tot : (∑ j, w j) = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ nc.ne']
  have safe' : safe l := fun u hu => ⟨(p u hu).1.le,by linarith [(p u hu).2]⟩
  have zero : 0 ∉ l := fun e => (lt_irrefl _) (p _ e).1
  let v : Sites l → ℝ := fun j => l.get j.1
  let y : Sites l → ℝ := fun j => point j.2
  have valid (j) : v j ∈ l := List.get_mem _ _
  have sites (u : ℝ) (hu : u ∈ l) (j : Nodes l) : ∃ t, v t = u ∧ y t = point j := by
    obtain ⟨f,h⟩ := List.mem_iff_get.mp hu
    exact ⟨(f,j),h,rfl⟩
  have nodes (j) : |y j| ≤ 1/2 := by
    unfold y
    obtain ⟨c,d⟩ := grid j.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨M,N,W,Z,X,h,g,a,d,e,f,t,q⟩ :=
    hidden b nd safe' k zero (@point l) grid_inj (by simp [Nodes]) sites sep cut pos tot
      valid nodes (by norm_num : (1:ℝ)/64 ≤ 1/4) (fun j => p _ (valid j))
      zero (by norm_num) (by norm_num : |(-1:ℝ)/8| ≤ 1/2)
      (fun j => if j = 0 then 3 else 0)
  exact ⟨M,N,w,W,Z,X,h,g,a,tot,d,e,f,t,q⟩

#print axioms blind
end
end Passive.MomentSplit.Jet
