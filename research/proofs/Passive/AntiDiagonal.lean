import Passive.AtomSecant

/-! In a basis indexed by anti-diagonals, each measured entry has only
two coefficients. The second coefficient is indexed by the lag. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Boundary

def center (x z : ℝ) (s : ℕ) := atom x z (s/2) (s-s/2)
def innerSum (x z : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | r+2 => p x z (r+1) + x * innerSum x z r

theorem entry (x z : ℝ) (i r : ℕ) :
    atom x z i (i+r) = center x z (2*i+r) - x^(i+1)*innerSum x z r := by
  induction r using Nat.twoStepInduction generalizing i with
  | zero =>
    rw [innerSum,mul_zero,sub_zero,center,show (2*i+0)/2 = i by omega,
      show 2*i+0-i = i+0 by omega]
  | one =>
    rw [innerSum,mul_zero,sub_zero,center,show (2*i+1)/2 = i by omega,
      show 2*i+1-i = i+1 by omega]
  | more r a _ =>
    have e : atom x z (i+1) (i+1+r)-atom x z i (i+(r+2)) = x^(i+1)*p x z (r+1) := by
      rw [show i+(r+2) = i+2+r by omega]
      exact single x z i r
    rw [a (i+1),show 2*(i+1)+r = 2*i+(r+2) by omega,pow_succ _ (i+1)] at e
    rw [innerSum]
    linarith

theorem inner_center (x z : ℝ) (r : ℕ) :
    innerSum x z (r+2) = center x z r := by
  have h := entry x z 0 r
  simp only [zero_add,mul_zero,pow_one,atom,p,one_mul] at h
  rw [innerSum]
  linarith

variable {ι : Type} [Fintype ι]
def coord (i r : ℕ) (s : ℕ) (x : ℝ) :=
  (if 2*i+r = s then (1:ℝ) else 0) - (if r = s+2 then x^(i+1) else 0)

theorem coordinate_sum (x z : ℝ) (i r m : ℕ) (b : 2*i+r < m) :
    (∑ s ∈ range m, coord i r s x * center x z s) = atom x z i (i+r) := by
  simp only [coord,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [sum_ite_eq,if_pos (mem_range.mpr b),entry]
  cases r with
  | zero => simp [innerSum]
  | succ r =>
    cases r with
    | zero => simp [innerSum]
    | succ r =>
      simp only [Nat.succ.injEq,inner_center]
      rw [sum_ite_eq,if_pos (mem_range.mpr (show r < m by omega))]

theorem collect (x z : ℝ) (i r : ι → ℕ) (c : ι → ℝ) (m : ℕ)
    (b : ∀ a, 2*i a+r a < m) :
    (∑ a, c a * atom x z (i a) (i a+r a)) =
    ∑ s ∈ range m, ((∑ a, if 2*i a+r a = s then c a else 0) -
      x*(∑ a, if r a = s+2 then c a*x^(i a) else 0))*center x z s := by
  simp_rw [mul_sum,← sum_sub_distrib,sum_mul]
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro a _
  rw [← coordinate_sum x z _ _ m (b a),mul_sum]
  apply sum_congr rfl
  intro s _
  unfold coord
  split_ifs <;> ring

#print axioms entry
#print axioms collect
end
end Passive.MomentSplit
