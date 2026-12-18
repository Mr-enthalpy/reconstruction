import Passive.Center

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset Boundary

def ray (z : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | j+2 => C z * ray z (j+1) - X * ray z j

theorem ray_eval (v z : ℝ) (i : ℕ) : eval v (ray z i) = p v z i := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [ray,p]
  | more i a b => rw [ray,eval_sub,eval_mul,eval_mul,eval_C,eval_X,b,a,p]

theorem ray_step (v z : ℝ) (i : ℕ) :
    eval v (derivative (ray z i)) = step v z i 0 := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [ray,step]
  | more i a b =>
    rw [ray,map_sub,derivative_mul,derivative_mul]
    simp only [derivative_C,derivative_X,eval_sub,eval_add,eval_mul,eval_zero,eval_C,
      eval_one,eval_X,b,a,ray_eval,step]
    ring

def col (z : ℝ) (i j : ℕ) := ray z (i+1)*ray z (j+1)
def cen (z : ℝ) (s : ℕ) := col z (s/2) (s-s/2)
theorem col_eval (v z : ℝ) (i j : ℕ) : eval v (col z i j) = atom v z i j := by
  rw [col,eval_mul,ray_eval,ray_eval,atom]
theorem col_step (v z : ℝ) (i j : ℕ) :
    eval v (derivative (col z i j)) = atomStep v z i j 0 := by
  rw [col,derivative_mul,eval_add,eval_mul,eval_mul,ray_step,ray_step,ray_eval,ray_eval,
    atomStep,zero_mul,add_zero]

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def score (i r : ι → ℕ) (c : ι → ℝ) (s : ℕ) : ℝ[X] :=
  C (∑ a, if 2*i a + r a = s then c a else 0) -
  ∑ a, if r a = s+2 then C (c a)*X^(i a+1) else 0

theorem score_eval (i r : ι → ℕ) (c : ι → ℝ) (s : ℕ) (v : ℝ) :
    eval v (score i r c s) = (∑ a, if 2*i a + r a = s then c a else 0) -
      v*(∑ a, if r a = s+2 then c a*v^i a else 0) := by
  rw [score,eval_sub,eval_C,eval_finset_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> simp [pow_succ]
  ring

theorem score_expansion (i r : ι → ℕ) (c : ι → ℝ) (m : ℕ) (b : ∀ a, 2*i a+r a < m)
    (z : ℝ) :
    (∑ a, C (c a)*col z (i a) (i a+r a)) = ∑ s ∈ range m, score i r c s * cen z s := by
  apply Polynomial.funext
  intro v
  simp only [eval_finset_sum,eval_mul,eval_C,cen,col_eval,score_eval]
  exact collect v z i r c m b

theorem from_columns (i r : ι → ℕ) (c : ι → ℝ) (m : ℕ) (b : ∀ a, 2*i a+r a < m)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : m ≤ Fintype.card κ)
    (v : ℝ)
    (e : ∀ j, (∑ a, c a * atom v (z j) (i a) (i a+r a)) = 0)
    (d : ∀ j, (∑ a, c a * atomStep v (z j) (i a) (i a+r a) 0) = 0) :
    ∀ s < m, eval v (score i r c s) = 0 ∧ eval v (derivative (score i r c s)) = 0 := by
  have f : ∀ s < m, eval v (score i r c s) = 0 := by
    apply unmix z inj v _ cnt
    intro j
    have t := congrArg (eval v) (score_expansion i r c m b (z j))
    simp only [eval_finset_sum,eval_mul,eval_C,cen,col_eval,e j] at t
    exact t.symm
  have g : ∀ s < m, eval v (derivative (score i r c s)) = 0 := by
    apply unmix z inj v _ cnt
    intro j
    have t := congrArg (fun p => eval v (derivative p)) (score_expansion i r c m b (z j))
    simp only [map_sum,eval_finset_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_add,
      eval_mul,eval_C,col_step,d j] at t
    refine Eq.trans (sum_congr rfl ?_) t.symm
    intro s hs
    rw [f s (mem_range.mp hs),zero_mul,add_zero,cen,col_eval,center]
  exact fun j hj => ⟨f j hj,g j hj⟩

#print axioms from_columns
end
end Passive.MomentSplit.Jet
