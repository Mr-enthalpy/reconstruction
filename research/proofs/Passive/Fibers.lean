import Passive.Rows

/-! Turning a uniform row approximation on the unit box into a risk certificate. -/
namespace Passive.Core
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B E : R → Prop} {e r z : R} {Z : Type}

/-- A bound on the *individual* row defect at z, independent of any scene pair.
At M = 1 it bounds the residual on the unit box. Homogeneity gives the other M
for linear predictors. Quantifying over M avoids any normalization at M = 0. -/
def Defect (L : (Nat → R) → Z) (d : Nat) (z ρ : R) :=
  ∃ predict : Z → R, ∀ (y : Nat → R) (M : R), 0 ≤ M →
    (∀ i ≤ d, Close (y i) 0 M) → Close (row z y 0 (d+1)) (predict (L y)) (M*ρ)

theorem pixel_bound {y : Nat → R} {t : R} (he : 0 ≤ e)
    (range : ∀ b t, B b → E t → 0 ≤ b*t ∧ 4*(b*t) ≤ 1)
    (h : Window d B E e y t) (i : Nat) (hi : i ≤ d) :
    Close (y i) 0 (3+e) := by
  obtain ⟨ht,b,hb,x,hx,hball,_⟩ := h
  have n := coord (x := fun j => y j-frame (b*t) x j) (Nat.lt_succ_of_le hi) he hball
  obtain ⟨l,u⟩ := range b t hb ht
  have a := hx.box i
  have := OrderedRing.mul_le_mul_of_nonneg_right u a.1
  have := OrderedRing.mul_le_mul_of_nonneg_right l a.1
  unfold Close at *
  cases i with
  | zero => simp only [frame] at n; grind
  | succ j =>
    have := hx.box j
    simp only [frame] at n
    grind

theorem from_defects (hc : Complete R) (hd : 0 < d) (he : 0 ≤ e)
    (range : ∀ b t, B b → E t → 0 ≤ b*t ∧ 4*(b*t) ≤ 1)
    (L : (Nat → R) → Z)
    (sep : ∀ b c t s, B b → B c → E t → E s → c*s ≤ b*t → ¬ Close t s (2*r) →
      ∃ z ρ : R, c*s ≤ z ∧ z ≤ b*t ∧ Defect L d z ρ ∧
        8*e + 6*(3+e)*ρ < b*t-c*s) :
    Can (Read L (Window d B E e)) r := by
  apply projected hc hd he
  intro b c t s hb hbc ht hs ord bad
  obtain ⟨z,ρ,lo,hi,⟨D,p⟩,sep'⟩ := sep b c t s hb hbc ht hs ord bad
  have := range b t hb ht
  have := range c s hbc hs
  refine ⟨z,0,0,6*(3+e)*ρ,by grind,by grind,by grind,by grind,by grind,by grind,by grind,?_⟩
  intro f g h k eq
  have a := p f (3+e) (by grind) (pixel_bound he range h)
  have b' := p g (3+e) (by grind) (pixel_bound he range k)
  rw [eq] at a
  unfold Close at *
  grind

/-- An actual k-row readout indexed by current-frame positions in the weight list. -/
def bank {k : Nat} (d : Nat) (nodes : Fin k → R) (y : Nat → R) (i : Fin k) :=
  row (nodes i) y 0 (d+1)

theorem bank_defect {k : Nat} (d : Nat) (nodes : Fin k → R) (i : Fin k) :
    Defect (bank d nodes) d (nodes i) 0 := by
  refine ⟨fun y => y i, ?_⟩
  intro y M _ _
  unfold Close bank
  grind

#print axioms pixel_bound
#print axioms from_defects
#print axioms bank_defect
end Passive.Core
