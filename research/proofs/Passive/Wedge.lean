import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Passive.Boundary

/-! Finite real Euclidean estimates for one leaking boundary column. -/
namespace Passive.Leak
noncomputable section
open Finset
abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def E (x : V n) := ∑ i, (x i)^2
def len (x : V n) := Real.sqrt (E x)
def dot (x y : V n) := ∑ i, x i*y i

theorem en (x : V n) : 0 ≤ E x := sum_nonneg fun _ _ => sq_nonneg _
theorem pos (x : V n) : 0 ≤ len x := Real.sqrt_nonneg _
theorem sq (x : V n) : len x ^ 2 = E x := Real.sq_sqrt (en x)
theorem zero_of (x : V n) (h : len x = 0) : x = 0 := by
  have hz := sq x
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hz
  funext i
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp hz.symm i (mem_univ _)
  exact sq_eq_zero_iff.mp e

theorem scale (a : ℝ) (x : V n) : len (a • x) = |a| * len x := by
  have h : E (a • x) = a^2*E x := by simp [E,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  have eq : len (a • x)^2 = (|a| * len x)^2 := by rw [sq,mul_pow,sq_abs,sq,h]
  nlinarith [pos (a • x), mul_nonneg (abs_nonneg a) (pos x)]

theorem tri (x y : V n) : len (x+y) ≤ len x + len y := by
  have cs : dot x y ^ 2 ≤ E x * E y := sum_mul_sq_le_sq_mul_sq univ x y
  have b : dot x y ≤ len x * len y := by
    rw [← sq x,← sq y,← mul_pow] at cs
    nlinarith [mul_nonneg (pos x) (pos y)]
  have eq : E (x+y) = E x + E y + 2*dot x y := by
    simp only [E,Pi.add_apply,dot,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  nlinarith [sq (x+y),sq x,sq y,pos x,pos y]

def wedge (w b : V n) (j i : Fin n) := w j * b i - b j * w i
def half (M : Fin n → Fin n → ℝ) (j i : Fin n) := if j < i then M j i else 0
def area (M : Fin n → Fin n → ℝ) := ∑ j, ∑ i, (M j i)^2

theorem gram (w b : V n) :
    area (half (wedge w b)) = E w * E b - dot w b ^ 2 := by
  have pair (j i : Fin n) : (half (wedge w b) j i)^2 + (half (wedge w b) i j)^2 =
      (w j)^2*(b i)^2 + (b j)^2*(w i)^2 - 2*(w j*b j)*(w i*b i) := by
    rcases lt_trichotomy j i with h|h|h
    · simp only [half,wedge,if_pos h,if_neg (not_lt.mpr h.le)]; ring
    · subst i; simp only [half,lt_self_iff_false,if_false]; ring
    · simp only [half,wedge,if_pos h,if_neg (not_lt.mpr h.le)]; ring
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun j _ => sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => pair j i))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h
  rw [sum_comm (f := fun j i => (half (wedge w b) i j)^2)] at h
  unfold area E dot
  linarith

/-- Squared norm bound for a skew matrix from its strict upper triangle alone. -/
theorem skew_bound (U : Fin n → Fin n → ℝ) (b w : V n)
    (hz : ∀ j i, ¬ j < i → U j i = 0)
    (hw : ∀ j, w j = ∑ i, (U j i - U i j)*b i) :
    E w ≤ area U * E b := by
  have id : ∑ j, ∑ i, U j i * half (wedge w b) j i = E w := by
    have pair (j i : Fin n) : U j i * half (wedge w b) j i =
        w j*(U j i*b i) - w i*(U j i*b j) := by
      by_cases h : j < i
      · rw [half,if_pos h,wedge]; ring
      · rw [hz j i h]; ring
    simp only [pair,sum_sub_distrib]
    rw [sum_comm (f := fun j i => w i*(U j i*b j)),← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,← mul_sum,← mul_sub,← sum_sub_distrib,pow_two]
    congr 1
    rw [hw j]
    simp only [sub_mul]
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n))
    (fun p => U p.1 p.2) (fun p => half (wedge w b) p.1 p.2)
  simp only [Fintype.sum_prod_type] at c
  rw [id] at c
  change E w ^ 2 ≤ area U * area (half (wedge w b)) at c
  rw [gram] at c
  have a : 0 ≤ area U := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_contra! h
  have p := lt_of_le_of_lt (mul_nonneg a (en b)) h
  nlinarith [mul_pos p (sub_pos.mpr h),mul_nonneg a (sq_nonneg (dot w b))]

end
end Passive.Leak
