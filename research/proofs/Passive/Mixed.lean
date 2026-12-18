import Passive.Assignment
import Passive.DetIntegral

namespace Passive.Quantile
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
  {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (X Y : Ω → ℂ)

def feature (j : Fin n) (z : ℂ) := ∑ i, A j i * z ^ i.val

def pairs (z : Fin n → ℂ) := ∏ i, ∏ j ∈ Ioi i, ‖z j - z i‖^2

def mixed (S : Finset (Fin n)) :=
  ∫ t : Fin n → Ω, pairs (fun i => (if i ∈ S then X else Y) (t i))
    ∂Measure.pi (fun _ => μ)

structure Diagonal (L : Fin n → ℝ) : Prop where
  int : ∀ j k, Integrable (fun t => feature A j (X t) * conj (feature A k (X t))) μ
  diag : ∀ j k, (∫ t, feature A j (X t) * conj (feature A k (X t)) ∂μ) =
    if j = k then (L j : ℂ) else 0

theorem factor (z : Fin n → ℂ) :
    ‖(Matrix.of (fun j i => feature A j (z i))).det‖^2 = ‖A.det‖^2 * pairs z := by
  have eq : Matrix.of (fun j i => feature A j (z i)) =
      A * (Matrix.vandermonde z).transpose := by
    ext
    simp [feature, Matrix.mul_apply,Matrix.vandermonde_apply]
  rw [eq,Matrix.det_mul,Matrix.det_transpose,Matrix.det_vandermonde,norm_mul,mul_pow]
  simp only [norm_prod,prod_pow,pairs]

variable {μ A X Y} {L : ℕ → ℝ}

theorem slots (hx : Diagonal μ A X (fun i => L i)) (hy : Diagonal μ A Y (fun _ => 1))
    (S : Finset (Fin n)) :
    ‖A.det‖^2 * mixed μ X Y S = assigned L S := by
  let f (i j : Fin n) (t : Ω) := feature A j ((if i ∈ S then X else Y) t)
  let w (i j : Fin n) := if i ∈ S then L j else 1
  have eq := diagonal_integral (fun _ => μ) f w
    (by
      intro i j k
      by_cases h : i ∈ S
      · simpa only [f,if_pos h] using hx.int j k
      · simpa only [f,if_neg h] using hy.int j k)
    (by
      intro i j k
      by_cases h : i ∈ S
      · simpa only [f,w,if_pos h] using hx.diag j k
      · simpa only [f,w,if_neg h] using hy.diag j k)
  have det (t : Fin n → Ω) : ‖(evaluation f t).det‖^2 =
      ‖A.det‖^2 * pairs (fun i => (if i ∈ S then X else Y) (t i)) := factor A _
  simp_rw [det] at eq
  rw [integral_const_mul] at eq
  simpa only [w,prod_ite_mem,univ_inter,mixed,assigned] using eq

theorem eight (hx : Diagonal μ A X (fun i => L i)) (hy : Diagonal μ A Y (fun _ => 1))
    (S : Finset (Fin n)) :
    mixed μ X Y (∅ : Finset (Fin n)) ≠ 0 ∧
    (generating L n).coeff S.card =
      (n.choose S.card : ℝ) * (mixed μ X Y S / mixed μ X Y (∅ : Finset (Fin n))) := by
  have den := slots hx hy (∅ : Finset (Fin n))
  simp only [assigned,prod_empty,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at den
  have pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have nz := ne_of_gt (pos.trans_eq den.symm)
  have nd := right_ne_zero_of_mul nz
  refine ⟨nd,?_⟩
  rw [← mul_div_assoc,eq_div_iff nd]
  apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
  have h := assignment L S
  rw [← slots hx hy,← den] at h
  linear_combination -h

#print axioms eight
end
end Passive.Quantile
