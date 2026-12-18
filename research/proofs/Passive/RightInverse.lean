import Passive.Erasure

namespace Passive.MomentSplit.Jet
noncomputable section
open Matrix


open Finset
variable {ι κ J I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J] [Fintype I]

theorem right_of_zero (S : Matrix ι J ℝ) (h : ∀ v, v ᵥ* S = 0 → ∀ a, v a = 0) :
    ∃ B : Matrix J ι ℝ, S * B = 1 := by
  have g : Function.Injective fun v => v ᵥ* (S*Sᵀ) := by
    intro x y e
    change x ᵥ* (S*Sᵀ) = y ᵥ* (S*Sᵀ) at e
    have u : (x-y) ᵥ* (S*Sᵀ) = 0 := by rw [sub_vecMul,e,sub_self]
    have z : ((x-y) ᵥ* S) ⬝ᵥ ((x-y) ᵥ* S) = 0 := by
      conv_lhs => rhs; rw [← mulVec_transpose]
      rw [← dotProduct_mulVec,mulVec_mulVec,dotProduct_mulVec,u,zero_dotProduct]
    have f : (x-y) ᵥ* S = 0 := by
      let w := (x-y) ᵥ* S
      change (∑ j, w j*w j) = 0 at z
      ext j
      have a := single_le_sum (f := fun j => w j*w j)
        (fun j _ => mul_self_nonneg _) (mem_univ j)
      change w j = 0
      nlinarith
    exact sub_eq_zero.mp (funext (h _ f))
  obtain ⟨T,b⟩ := exists_right_inverse_iff_isUnit.mpr (vecMul_injective_iff_isUnit.mp g)
  exact ⟨Sᵀ*T,by rw [← Matrix.mul_assoc,b]⟩

def design (i r : ι → ℕ) (v y : I → ℝ) (n : ℕ) : Matrix ι (Fin n ⊕ I) ℝ :=
  Matrix.of fun a => Sum.elim (fun j => if r a = j.val then 1 else 0)
    (fun j => atom (v j) (y j) (i a) (i a+r a))

def perturb (i r : ι → ℕ) (v y : I → ℝ) (a : ι) (j : I) :=
  atomStep (v j) (y j) (i a) (i a+r a)

theorem onto {i r : ι → ℕ} {v y : I → ℝ} {l : List ℝ}
    (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : 4*l.length+7 ≤ Fintype.card κ)
    (sites : ∀ u ∈ l, ∀ j, ∃ t, v t = u ∧ y t = z j)
    (sep : distinct i r) (cut : missing i r l.length) :
    ∃ B : Matrix ((Fin (2*l.length+4) ⊕ I) ⊕ I) ι ℝ, secants (design i r v y (2*l.length+4)) (perturb i r v y) 0 * B = 1 := by
  apply right_of_zero
  intro c h
  have zero (a : Fin (2*l.length+4)) :
      (∑ j, c j * (if r j = a.val then 1 else 0)) = 0 := congrFun h (.inl (.inl a))
  have st : stationary r c := by
    intro T
    let f := fun a => (⟨r a,by have := b a;omega⟩ : Fin (2*l.length+4))
    have t : ∑ j, c j*T (r j) = ∑ j, ∑ a : Fin (2*l.length+4),
        c j*(if r j = a.val then 1 else 0)*T a.val := by
      apply sum_congr rfl
      intro j _
      rw [sum_eq_single (f j)]
      · simp [f]
      · intro a _ ne
        have q : r j ≠ a.val := fun e => ne (Fin.ext e.symm)
        simp [q]
      · simp
    rw [t,sum_comm]
    apply sum_eq_zero
    intro a _
    rw [← sum_mul,zero,zero_mul]
  apply no_annihilator b nd s k p z inj cnt st sep cut
  · intro u hu j
    obtain ⟨t,rfl,eq⟩ := sites u hu j
    rw [← eq]
    exact congrFun h (.inl (.inr t))
  · intro u hu j
    obtain ⟨t,rfl,eq⟩ := sites u hu j
    rw [← eq]
    have g := congrFun h (.inr t)
    simp only [vecMul,dotProduct,secants,of_apply,Sum.elim_inr,neg_zero,perturb,
      Pi.zero_apply] at g
    simpa only [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using g

#print axioms onto
end
end Passive.MomentSplit.Jet
