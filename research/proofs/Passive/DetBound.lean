import Passive.Mixed

namespace Passive.Quantile
noncomputable section
open Finset Equiv MeasureTheory
variable {n : ℕ}

theorem sum_bound {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ‖∑ i, f i‖^2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖f i‖)

theorem det_bound (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖^2 ≤ (n.factorial:ℝ) * ∑ σ : Perm (Fin n), ∏ i, ‖M (σ i) i‖^2 := by
  rw [Matrix.det_apply']
  apply (sum_bound _).trans
  rw [Fintype.card_perm,Fintype.card_fin]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [norm_mul,norm_prod,prod_pow]
  rcases Int.units_eq_one_or (Perm.sign σ) with e|e <;> simp [e]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
  {A : Matrix (Fin n) (Fin n) ℂ} {X Y : Ω → ℂ} {L : ℕ → ℝ}

theorem pair_bound (hx : Diagonal μ A X (fun i => L i)) (hy : Diagonal μ A Y (fun _ => 1))
    {C : ℝ}
    (ex : ∀ i θ, ‖feature A i (X θ)‖^2 ≤ C * L i)
    (ey : ∀ i θ, ‖feature A i (Y θ)‖^2 ≤ C)
    (S : Finset (Fin n)) (t : Fin n → Ω) :
    pairs (fun i => (if i ∈ S then X else Y) (t i)) ≤
      n.factorial * C ^ n * mixed μ X Y S := by
  have den := slots hx hy (∅ : Finset (Fin n))
  simp only [assigned,prod_empty,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at den
  have pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have nz := left_ne_zero_of_mul (ne_of_gt (pos.trans_eq den.symm))
  let z := fun i => (if i ∈ S then X else Y) (t i)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (sq_nonneg ‖A.det‖) (Ne.symm nz))
  rw [← factor, mul_left_comm _ ((n.factorial:ℝ)*C^n),slots hx hy,mul_assoc,assigned,mul_sum]
  refine (det_bound _).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) pos.le)
  intro σ _
  calc
    _ ≤ ∏ i, (C * (if i ∈ S then L (σ i) else 1)) := by
      apply prod_le_prod (fun _ _ => sq_nonneg _)
      intro i _
      simp only [Matrix.of_apply]
      by_cases h : i ∈ S
      · simpa only [if_pos h] using ex (σ i) (t i)
      · simpa only [if_neg h,mul_one] using ey (σ i) (t i)
    _ = _ := by rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,
        prod_ite_mem,univ_inter]

#print axioms pair_bound
end
end Passive.Quantile
