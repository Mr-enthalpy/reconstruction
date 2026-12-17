import Passive.Satellite

/-! Transfer of a known-state guarantee to any fixed statistic under uncertain η. -/
namespace Passive.Satellite
open Core
noncomputable section

def right (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => x i

def side (l t : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  x (i+1) - right x i + (l-1)*t*x i

theorem diff (x : ℕ → ℝ) (l t η θ : ℝ)
    (a : 0 ≤ η) (b : 0 ≤ θ) (i : ℕ) :
    raw η l t x i - raw θ l t x i =
    ((η-θ)/((1+η)*(1+θ))) * side l t x i := by
  have hn : 1+η ≠ 0 := by linarith
  have hm : 1+θ ≠ 0 := by linarith
  unfold raw
  rw [div_sub_div _ _ hn hm, div_mul_eq_mul_div]
  congr 1
  cases i <;> simp only [frame,side,right] <;> ring

theorem total (x : ℕ → ℝ) (d : ℕ) :
    energy (right x) (d+1) = energy x d ∧
    energy (fun i => x (i+1)) d + x 0*x 0 = energy x (d+1) := by
  induction d with
  | zero => simp [energy,right]
  | succ n ih =>
    constructor
    · rw [energy,ih.1,right,energy]
    · rw [energy,energy]
      linarith [ih.2]

theorem three (a b c : ℝ) :
    (a-b+c)*(a-b+c) ≤ 3*(a*a+b*b+c*c) := by
  nlinarith [sq_nonneg (a+b),sq_nonneg (a-c),sq_nonneg (b+c)]

theorem sum_three (x : ℕ → ℝ) (l t : ℝ) (small : |(l-1)*t| ≤ 1) (n : ℕ) :
    energy (side l t x) n ≤ 3*(energy (fun i => x (i+1)) n +
      energy (right x) n + energy x n) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have h : ((l-1)*t*x n)*((l-1)*t*x n) ≤ x n*x n := by
      have h := (abs_le.mp small)
      have g : ((l-1)*t)*((l-1)*t) ≤ 1 := by nlinarith [h.1,h.2]
      have k := mul_le_mul_of_nonneg_right g (mul_self_nonneg (x n))
      linarith
    have p := three (x (n+1)) (right x n) ((l-1)*t*x n)
    simp only [energy,side] at *
    linarith

theorem side_bound {x : ℕ → ℝ} {d : ℕ} (hx : Scene d x)
    (l t : ℝ) (small : |(l-1)*t| ≤ 1) :
    energy (side l t x) (d+1) ≤ 36 := by
  have e := hx.bound
  have z : energy x (d+1) = energy x d := by
    rw [energy,hx.dark d le_rfl,mul_zero,add_zero]
  have z' : energy x (d+1+1) = energy x d := by
    rw [energy,hx.dark (d+1) (by omega),mul_zero,add_zero,z]
  have s := sum_three x l t small (d+1)
  linarith [(total x d).1,(total x (d+1)).2,mul_self_nonneg (x 0)]

theorem energy_transfer (w y z : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (eq : ∀ i, z i = y i + c*w i) :
    energy z n ≤ 2*energy y n + 2*(c*c)*energy w n := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    simp only [energy,eq n]
    nlinarith [sq_nonneg (y n - c*w n)]

theorem nominal {d : ℕ} {l t η θ δ ε : ℝ} {y x : ℕ → ℝ}
    (hx : Scene d x) (small : |(l-1)*t| ≤ 1)
    (hn : 0 ≤ η) (hm : 0 ≤ θ) (gap : |η-θ| ≤ δ) (he : 0 ≤ ε)
    (h : Ball d ε y (raw η l t x)) :
    Ball d (2*ε+9*δ) y (raw θ l t x) := by
  let c := (η-θ)/((1+η)*(1+θ))
  have hδ := (abs_nonneg _).trans gap
  have k : |c| ≤ δ := by
    unfold c
    rw [abs_div,abs_of_nonneg (show 0 ≤ (1+η)*(1+θ) by positivity),
      div_le_iff₀ (by positivity : 0 < (1+η)*(1+θ))]
    have den : 1 ≤ (1+η)*(1+θ) := by nlinarith
    exact gap.trans (by simpa using mul_le_mul_of_nonneg_left den hδ)
  have k₂ : c*c ≤ δ*δ := by nlinarith [abs_le.mp k, sq_abs c,abs_nonneg c]
  have ht := energy_transfer (side l t x) (fun i => y i - raw η l t x i)
    (fun i => y i - raw θ l t x i) c (d+1)
    (by intro i; unfold c; linarith [diff x l t η θ hn hm i])
  unfold Ball at *
  nlinarith [mul_le_mul_of_nonneg_left (side_bound hx l t small) (mul_self_nonneg c),
    mul_nonneg he hδ]

theorem transfer {d : ℕ} {a b left right θ l ε r : ℝ} {Z : Type}
    (L : (ℕ → ℝ) → Z) (ha : 0 ≤ a) (hb : b ≤ 1/4) (hn : 0 ≤ left)
    (hθ : Band left right θ) (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε)
    (nom : Can (Read L (Joint d a b θ θ l (2*ε+9*(right-left)))) r) :
    Can (Read L (Joint d a b left right l ε)) r := by
  obtain ⟨D,good⟩ := nom
  refine ⟨D,?_⟩
  rintro z t ⟨y,⟨ht,η,x,hη,hx,p,tail⟩,eq⟩
  have small : |(l-1)*t| ≤ 1 := by
    have a := ha.trans ht.1
    have c := ht.2.trans hb
    apply abs_le.mpr
    constructor <;> nlinarith
  have gap : |η-θ| ≤ right-left :=
    abs_le.mpr ⟨by linarith [hη.1,hθ.2],by linarith [hη.2,hθ.1]⟩
  exact good z t ⟨y,⟨ht,θ,x,⟨le_rfl,le_rfl⟩,hx,
    nominal hx small (hn.trans hη.1) (hn.trans hθ.1) gap he p,tail⟩,eq⟩

theorem restrict_state {d : ℕ} {a b left right θ l ε r : ℝ} {Z : Type}
    (L : (ℕ → ℝ) → Z) (hθ : Band left right θ)
    (joint : Can (Read L (Joint d a b left right l ε)) r) :
    Can (Read L (Joint d a b θ θ l ε)) r := by
  obtain ⟨D,good⟩ := joint
  refine ⟨D,?_⟩
  rintro z t ⟨y,⟨ht,η,x,hη,hx,p,tail⟩,eq⟩
  have : η = θ := le_antisymm hη.2 hη.1
  subst η
  exact good z t ⟨y,⟨ht,θ,x,hθ,hx,p,tail⟩,eq⟩

#print axioms transfer
#print axioms restrict_state
end
end Passive.Satellite
