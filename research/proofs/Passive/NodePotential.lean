import Passive.NodeBounds

namespace Passive.Nodes
noncomputable section
open Arc Finset Polynomial Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℂ} {h : ℝ}

/-- Full sum, including the node being exchanged. -/
def potential (h : ℝ) (v : ι → ℂ) (z : ℂ) :=
  ∑ j, log (max h ‖z - v j‖)

def separated (h : ℝ) (v : ι → ℂ) :=
  ∀ i j, j ≠ i → h ≤ ‖v i-v j‖

omit [Fintype ι] in
theorem injective (hh : 0 < h) (s : separated h v) : Function.Injective v := by
  intro i j e
  by_contra ne
  have g := hh.trans_le (s i j (Ne.symm ne))
  rw [e,sub_self,norm_zero] at g
  exact lt_irrefl _ g

theorem potential_bound (hh : 0 < h) (s : separated h v) (i : ι) (z : ℂ) :
    ‖(cardP v i).eval z‖ ≤ exp (potential h v z - potential h v (v i)) := by
  let f (j : ι) := log (max h ‖z - v j‖) - log (max h ‖v i - v j‖)
  have pos : 0 ≤ f i := by
    unfold f
    rw [sub_self,norm_zero,max_eq_left hh.le]
    exact sub_nonneg.mpr (log_le_log hh (le_max_left ..))
  have u : ∑ j ∈ univ.erase i, f j ≤ potential h v z - potential h v (v i) := by
    rw [potential,potential,← sum_sub_distrib]
    change _ ≤ ∑ j, f j
    rw [← sum_erase_add _ f (mem_univ i)]
    exact le_add_of_nonneg_right pos
  apply le_trans _ (exp_le_exp.mpr u)
  rw [cardP,Lagrange.basis,eval_prod,norm_prod,exp_sum]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j hj
  have g := s i j (mem_erase.mp hj).1
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv]
  unfold f
  rw [exp_sub,max_eq_right g,exp_log (hh.trans_le (le_max_left ..)),
    exp_log (hh.trans_le g),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

theorem two_sided {n k m : ℕ} {E : Set ℝ} {s : Fin k → ℝ} {q : Fin (m+1) → ℂ}
    {y : Fin (k+1) → ℝ} {p : Fin m → ℂ} {A C δ : ℝ} (hn : n = k+1+m)
    (hh : 0 < h) (sx : separated h (nodes s q)) (sy : separated h (nodes y p))
    (unit : ∀ i, ‖q i‖ = 1) (inside : ∀ i, y i ∈ E)
    (xe : ∀ t ∈ E, potential h (nodes s q) (-(t:ℂ)) ≤ A + δ)
    (xc : ∀ j, C - δ ≤ potential h (nodes s q) (q j))
    (ye : ∀ i, A - δ ≤ potential h (nodes y p) (-(y i:ℂ)))
    (yc : ∀ θ, potential h (nodes y p) (unitCircle θ) ≤ C + δ) :
    exp (A-C-2*δ)/((k:ℝ)+1) ≤ best E k n ∧ best E k n ≤ fixed E n s ∧
    fixed E n s ≤ ((m:ℝ)+1)*(√(n:ℝ)*exp (A-C+2*δ)) := by
  have u (t) (ht : t ∈ E) (j) :
      ‖(cardP (nodes s q) (.inr j)).eval (-(t:ℂ))‖ ≤ exp (A-C+2*δ) := by
    apply (potential_bound hh sx _ _).trans
    apply exp_le_exp.mpr
    change potential h (nodes s q) _ - potential h (nodes s q) (q j) ≤ _
    linarith [xe t ht,xc j]
  have v (i) (θ) :
      ‖(cardP (nodes y p) (.inl i)).eval (unitCircle θ)‖ ≤ exp (C-A+2*δ) := by
    apply (potential_bound hh sy _ _).trans
    apply exp_le_exp.mpr
    change potential h (nodes y p) _ - potential h (nodes y p) (-(y i:ℂ)) ≤ _
    linarith [yc θ,ye i]
  have b := certificate hn (injective hh sx) (injective hh sy) unit inside
    (exp_pos _).le (exp_pos _) u v
  have e : 1/(((k:ℝ)+1)*exp (C-A+2*δ)) = exp (A-C-2*δ)/((k:ℝ)+1) := by
    rw [show A-C-2*δ = -(C-A+2*δ) by ring,exp_neg,one_div,mul_inv_rev,div_eq_mul_inv]
  rwa [e] at b

#print axioms potential_bound
#print axioms two_sided
end
end Passive.Nodes
