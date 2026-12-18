import Passive.Fold

/-! Relative approximation is approximation of the unit rays. The encoding
subspace is the range of one fixed synthesis map with k columns. -/
namespace Passive.Leak
noncomputable section
open Finset
variable {n k : ℕ} {I : Type} {η c l u : ℝ}

def Fits (k : ℕ) (x : I → V n) (r : ℝ) :=
  0 ≤ r ∧ ∃ A : V k →ₗ[ℝ] V n, ∀ i, ∃ v, len (x i - A v) ≤ r * len (x i)

def width (k : ℕ) (x : I → V n) := sInf {r | Fits k x r}

theorem feasible (k : ℕ) (x : I → V n) : Fits k x 1 := by
  refine ⟨zero_le_one,0,fun i => ⟨0,?_⟩⟩
  simp

theorem below {x : I → V n} {r : ℝ} (hr : Fits k x r) : width k x ≤ r :=
  csInf_le ⟨0,fun _ h => h.1⟩ hr

theorem fit_inf {x : I → V n} {z a : ℝ} (ha : 0 < a)
    (h : ∀ r, Fits k x r → z ≤ a*r) : z ≤ a*width k x := by
  rw [mul_comm,← div_le_iff₀ ha]
  apply le_csInf (show {r | Fits k x r}.Nonempty from ⟨1,feasible _ _⟩)
  intro r hr
  rw [div_le_iff₀ ha,mul_comm]
  exact h r hr

def Bounds (F : V n →ₗ[ℝ] V n) (l u : ℝ) :=
  ∀ x, l * len x ≤ len (F x) ∧ len (F x) ≤ u * len x

theorem push {F : V n →ₗ[ℝ] V n} {x : I → V n} (hl : 0 < l) (hu : 0 < u)
    (b : Bounds F l u) :
    l * width k (fun i => F (x i)) ≤ u * width k x := by
  apply fit_inf hu
  rintro r ⟨hr,A,h⟩
  rw [mul_comm,← le_div_iff₀ hl]
  apply below
  refine ⟨by positivity,F.comp A,?_⟩
  intro i
  obtain ⟨v,hv⟩ := h i
  refine ⟨v,?_⟩
  rw [LinearMap.comp_apply,← map_sub,div_mul_eq_mul_div,le_div_iff₀ hl]
  calc
    _ ≤ u*(r*len (x i))*l :=
      mul_le_mul_of_nonneg_right ((b _).2.trans (mul_le_mul_of_nonneg_left hv hu.le)) hl.le
    _ = u*r*(l*len (x i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (b _).1 (by positivity)

theorem asEquiv {F : V n →ₗ[ℝ] V n} (hl : 0 < l) (b : Bounds F l u) :
    Function.Bijective F := by
  have h : Function.Injective F := by
    intro x y he
    have p := (b (x-y)).1
    rw [map_sub,he,sub_self,show len (0 : V n) = 0 by simp [len,E]] at p
    exact sub_eq_zero.mp (zero_of _ (le_antisymm (le_of_mul_le_mul_left
      (by simpa using p : l*len (x-y) ≤ l*0) hl) (pos _)))
  exact ⟨h,LinearMap.surjective_of_injective h⟩

theorem compare {F : V n →ₗ[ℝ] V n} (hl : 0 < l) (hu : 0 < u)
    (b : Bounds F l u) (k : ℕ) (x : I → V n) :
    l * width k (fun i => F (x i)) ≤ u * width k x ∧
    l * width k x ≤ u * width k (fun i => F (x i)) := by
  refine ⟨push hl hu b,?_⟩
  let G := LinearEquiv.ofBijective F (asEquiv hl b)
  have inv : Bounds G.symm.toLinearMap (1/u) (1/l) := by
    intro y
    have h := b (G.symm y)
    have eq : F (G.symm y) = y := G.apply_symm_apply y
    rw [eq] at h
    change 1/u * len y ≤ len (G.symm y) ∧ len (G.symm y) ≤ 1/l * len y
    constructor
    · rw [div_mul_eq_mul_div,div_le_iff₀ hu,one_mul,mul_comm]
      exact h.2
    · rw [div_mul_eq_mul_div,le_div_iff₀ hl,one_mul,mul_comm]
      exact h.1
  have q := push (k := k) (x := fun i => G (x i)) (by positivity) (by positivity) inv
  simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,div_mul_eq_mul_div,one_mul] at q
  rw [div_le_div_iff₀ hu hl,mul_comm, mul_comm _ u] at q
  exact q

theorem compose {F G : V n →ₗ[ℝ] V n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : Bounds F l u) (g : Bounds G a b) : Bounds (G.comp F) (a*l) (b*u) := by
  intro x
  rw [mul_assoc,mul_assoc,LinearMap.comp_apply]
  exact ⟨(mul_le_mul_of_nonneg_left (f _).1 ha).trans (g _).1,
    (g _).2.trans (mul_le_mul_of_nonneg_left (f _).2 hb)⟩

theorem perturb (b : V n) (hi : η^2 < 1) (hc : 0 ≤ c)
    (h : η^2 * E b ≤ c^2 * (1-η^2)) : Bounds (T η b) (1-c) (1+c) := by
  intro x
  let y := η • W η b x
  have e : len y ^ 2 = η^2 * E (W η b x) := by rw [scale,mul_pow,sq_abs,sq]
  have a : len y ^ 2 ≤ (c*len x)^2 := by
    rw [e,mul_pow,sq]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hi)
    have p := mul_le_mul_of_nonneg_left (uniform η b x hi.le) (sq_nonneg η)
    have q := mul_nonneg (pow_nonneg (sq_nonneg η) n)
      (mul_nonneg (sq_nonneg η) (mul_nonneg (en x) (en b)))
    linarith [mul_le_mul_of_nonneg_right h (en x)]
  have hy : len y ≤ c*len x := by nlinarith [mul_nonneg hc (pos x)]
  have neg : len (-y) = len y := by simpa using scale (-1) y
  have rev := tri (x+y) (-y)
  rw [add_neg_cancel_right,neg] at rev
  change (1-c)*len x ≤ len (x+y) ∧ len (x+y) ≤ (1+c)*len x
  constructor <;> linarith [tri x y]

/-- L is the inverse transpose of the shared in-window response. -/
theorem theorem18 {L : V n →ₗ[ℝ] V n} (hl : 0 < l) (hu : 0 < u)
    (hL : Bounds L l u) (b : V n) (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (h : η^2 * E b ≤ c^2 * (1-η^2)) (k : ℕ) (z : I → ℝ) :
    let x := fun i => ray n η (z i)
    let y := fun i => L (T η b (x i))
    l*(1-c)*width k y ≤ u*(1+c)*width k x ∧
    l*(1-c)*width k x ≤ u*(1+c)*width k y :=
  compare (mul_pos hl (sub_pos.mpr ht)) (mul_pos hu (by linarith))
    (compose hl.le hu.le (perturb b hi hc h) hL) k _

#print axioms compare
#print axioms perturb
#print axioms theorem18
end
end Passive.Leak
