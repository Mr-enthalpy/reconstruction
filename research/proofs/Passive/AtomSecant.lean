import Passive.Secant

/-! The exact secant construction for the physical recurrence, with
arbitrary observed entries and a finite set of free linear columns. -/
namespace Passive.MomentSplit
noncomputable section
open Matrix Filter Boundary
open scoped Topology

def step (v z : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | j+2, t => z*step v z (j+1) t - (v+t)*step v z j t - p v z j

theorem step_cont (v z : ℝ) (j : ℕ) : Continuous (step v z j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more j a b =>
    exact ((continuous_const.mul b).sub
      ((continuous_const.add continuous_id).mul a)).sub continuous_const

theorem step_eq (v z t : ℝ) (j : ℕ) :
    p (v+t) z j = p v z j + t*step v z j t := by
  induction j using Nat.twoStepInduction with
  | zero | one => simp [p,step]
  | more j a b =>
    rw [p,p,step,b,a]
    ring

def atomStep (v z : ℝ) (i j : ℕ) (t : ℝ) :=
  step v z (i+1) t * (p v z (j+1) + t * step v z (j+1) t) +
    p v z (i+1) * step v z (j+1) t

theorem atom_cont (v z : ℝ) (i j : ℕ) : Continuous (atomStep v z i j) :=
  ((step_cont _ _ _).mul (continuous_const.add
    (continuous_id.mul (step_cont _ _ _)))).add (continuous_const.mul (step_cont _ _ _))

theorem atom_eq (v z : ℝ) (i j : ℕ) (t : ℝ) :
    atom (v+t) z i j = atom (v+0) z i j + t*atomStep v z i j t := by
  simp only [atom,atomStep,add_zero,step_eq v z t]
  ring

theorem atom_split {R J I : Type} [Fintype R] [DecidableEq R] [Fintype J] [Fintype I]
    (A : Matrix R J ℝ) (v z w : I → ℝ) (p : ∀ i, 0 < w i)
    (row col : R → ℕ) (B : Matrix (J ⊕ I) R ℝ)
    (right : secants A (fun r i => atomStep (v i) (z i) (row r) (col r)) 0 * B = 1)
    (u y : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (d : J → ℝ) (a b : I → ℝ),
      (∀ j, |d j| < 1) ∧ (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = w i/2) ∧
      ∀ r, t^2*atom u y (row r) (col r) + (∑ j, t*d j*A r j) +
        (∑ i, (a i*atom (v i+t) (z i) (row r) (col r) +
          b i*atom (v i+ -t) (z i) (row r) (col r))) =
        ∑ i, w i/2 * atom (v i) (z i) (row r) (col r) := by
  have f := split_solve A (fun r i t => atom (v i+t) (z i) (row r) (col r))
    _ (fun r i => atom_cont (v i) (z i) (row r) (col r))
    (fun _ _ _ => atom_eq ..) B right (fun r => atom u y (row r) (col r)) w p
  simpa only [add_zero] using f

#print axioms step_eq
#print axioms atom_split
end
end Passive.MomentSplit
