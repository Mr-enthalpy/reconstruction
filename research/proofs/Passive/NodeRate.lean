import Passive.NodeSpacing

namespace Passive.Nodes
noncomputable section
open Real Arc
variable {n k m j l : ℕ} {C A B : ℝ} {μ ν : Balls}

def cutoff (C : ℝ) := log (4*(C+1))
def cost (C : ℝ) := 2*(cutoff C*3+1/2)
def loss (C : ℝ) := exp 2 * (4*(C+1))^12

theorem parameters (hc : 0 ≤ C) :
    0 < cutoff C ∧ radius (cutoff C) ≤ 3/4 ∧ C*exp (-cutoff C) < 1/2 ∧
      exp (2*cost C) = loss C := by
  have p : 0 < 4*(C+1) := by positivity
  have e : exp (cutoff C) = 4*(C+1) := exp_log p
  refine ⟨log_pos (by linarith),?_,?_,?_⟩
  · rw [radius,show -2*cutoff C = -(cutoff C + cutoff C) by ring,exp_neg,exp_add,e]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [exp_neg,e,← div_eq_mul_inv,div_lt_iff₀ p]
    linarith
  · rw [loss,← e,← exp_nat_mul,← exp_add]
    congr 1
    unfold cost
    push_cast
    ring

def P (k m : ℕ) (μ ν : Balls) (z : ℂ) :=
  reference (k+m) (combined k m μ ν z)

theorem Grid.bound {s : Fin j → ℝ} {q : Fin l → ℂ} (g : Grid k m s q μ ν)
    (hc : 0 ≤ C) (h : ∀ z, ‖z‖ ≤ 1 → Profile C (combined k m μ ν z))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    |potential (radius (cutoff C)) (nodes s q) z - (P k m μ ν z + log 2)| ≤ cost C := by
  have box (i) : ‖z - nodes s q i‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    cases i with
    | inl i =>
      rw [nodes,Sum.elim_inl,norm_neg]
      linarith [g.box i]
    | inr i =>
      rw [nodes,Sum.elim_inr,g.unit]
      linarith
  obtain ⟨pos,_,small,_⟩ := parameters hc
  have e : reference (Fintype.card (Fin j ⊕ Fin l)) (combined k m μ ν z) =
      P k m μ ν z + log 2 := by
    have size := g.size
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      show j+l = k+m+1 by omega,P,reference,reference]
    push_cast
    ring
  rw [← e]
  exact (comparison pos.le box (h z hz) (fun u hu => g.error z hz u hu.1)).trans
    (by unfold cost; linarith)

/-- The mass on the two blocks is k and m. Each grid adds one
node to exactly one block. Potentials are evaluated before adding it. -/
theorem theorem16_profile {E : Set ℝ} {s : Fin k → ℝ} {q : Fin (m+1) → ℂ}
    {y : Fin (k+1) → ℝ} {p : Fin m → ℂ} (hn : n = k+1+m)
    (gx : Grid k m s q μ ν) (gy : Grid k m y p μ ν)
    (hc : 0 ≤ C) (h : ∀ z, ‖z‖ ≤ 1 → Profile C (combined k m μ ν z))
    (box : ∀ t ∈ E, ‖(t:ℂ)‖ ≤ 1) (inside : ∀ i, y i ∈ E)
    (line : ∀ t ∈ E, P k m μ ν (-(t:ℂ)) = A)
    (circle : ∀ θ, P k m μ ν (unitCircle θ) ≤ B) (touch : ∀ i, B ≤ P k m μ ν (q i)) :
    exp (A-B)/(((k:ℝ)+1)*loss C) ≤ best E k n ∧ best E k n ≤ fixed E n s ∧
    fixed E n s ≤ ((m:ℝ)+1)*(√(n:ℝ)*(exp (A-B)*loss C)) := by
  obtain ⟨pos,r,small,e⟩ := parameters hc
  have neg (t) (ht : t ∈ E) : ‖-(t:ℂ)‖ ≤ 1 := by rw [norm_neg]; exact box t ht
  have up : exp ((A+log 2)-(B+log 2)+2*cost C) = exp (A-B)*loss C := by
    rw [add_sub_add_right_eq_sub,exp_add,e]
  have low : exp ((A+log 2)-(B+log 2)-2*cost C)/((k:ℝ)+1) =
      exp (A-B)/(((k:ℝ)+1)*loss C) := by
    rw [add_sub_add_right_eq_sub,exp_sub,e,div_div, mul_comm (loss C)]
  rw [← up,← low]
  apply two_sided hn (rpos _) (gx.gaps pos r small h) (gy.gaps pos r small h) gx.unit inside
  · intro t ht
    linarith [(abs_le.mp (gx.bound hc h _ (neg t ht))).2,line t ht]
  · intro i
    linarith [(abs_le.mp (gx.bound hc h _ (gx.unit i).le)).1,touch i]
  · intro i
    linarith [(abs_le.mp (gy.bound hc h _ (neg _ (inside i)))).1,line _ (inside i)]
  · intro θ
    have w : ‖unitCircle θ‖ ≤ 1 := by simp [unitCircle,Complex.norm_exp]
    linarith [(abs_le.mp (gy.bound hc h _ w)).2,circle θ]

#print axioms Grid.bound
#print axioms theorem16_profile
end
end Passive.Nodes
