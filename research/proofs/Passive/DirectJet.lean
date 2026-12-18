import Passive.EntryJet

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : List ℝ} {n m : ℕ}

def stationary (r : ι → ℕ) (c : ι → ℝ) :=
  ∀ T : ℕ → ℝ, ∑ a, c a * T (r a) = 0

theorem scores_parity (i r : ι → ℕ) (c : ι → ℝ) (b : ∀ a, 2*i a+r a < m)
    (h : stationary r c) : parity (score i r c) m := by
  intro j _
  simp only [score_eval,zero_mul,sub_zero]
  have a : ∀ s, (if s%2 = j then (∑ t, if 2*i t+r t = s then c t else 0) else 0) =
      ∑ t, if 2*i t+r t = s then (if s%2 = j then c t else 0) else 0 := by
    intro s
    split <;> simp_all only [ite_self,sum_const_zero]
  simp_rw [a]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl ?_) (h (fun y => if y%2 = j then 1 else 0))
  intro t _
  rw [sum_ite_eq,if_pos (mem_range.mpr (b t)),show (2*i t+r t)%2 = r t%2 by omega]
  split <;> simp

theorem scores_ends (i r : ι → ℕ) (c : ι → ℝ) (h : stationary r c) (s : ℕ) :
    eval 0 (score i r c s) = eval 1 (score i r c s) := by
  have q := h (fun y => if y = s+2 then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at q
  simp [score_eval,q]

theorem scores_degree (i r : ι → ℕ) (c : ι → ℝ) (b : ∀ a, i a+r a < n) (s : ℕ) :
    (score i r c s).natDegree ≤ n-2-s := by
  unfold score
  refine natDegree_sub_le _ _ |>.trans (max_le (by rw [natDegree_C]; omega) ?_)
  apply natDegree_sum_le_of_forall_le
  intro a _
  split
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    have := b a
    omega
  · simp

theorem scores_vanish (i r : ι → ℕ) (c : ι → ℝ) (b : ∀ a, 2*i a+r a < m)
    {s : ℕ} (hs : m ≤ s) : score i r c s = 0 := by
  have u (a : ι) : 2*i a+r a ≠ s := by have := b a; omega
  have v (a : ι) : r a ≠ s+2 := by have := b a; omega
  simp [score,u,v]

theorem unique_score (i r : ι → ℕ) (c : ι → ℝ) (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : 4*l.length+7 ≤ Fintype.card κ)
    (h : stationary r c)
    (e : ∀ v ∈ l, ∀ j, (∑ a, c a * atom v (z j) (i a) (i a+r a)) = 0)
    (d : ∀ v ∈ l, ∀ j, (∑ a, c a * atomStep v (z j) (i a) (i a+r a) 0) = 0) :
    ∃ u : ℝ, score i r c 0 = C u * (X*(1-X)*poly l^2) ∧ ∀ j, 0 < j → score i r c j = 0 := by
  have f (a : ι) : 2*i a+r a < 4*l.length+7 := by have := b a; omega
  have g (j : ℕ) (v : ℝ) (hv : v ∈ l) :
      eval v (score i r c j) = 0 ∧ eval v (derivative (score i r c j)) = 0 := by
    rcases lt_or_ge j (4*l.length+7) with y|y
    · exact from_columns i r c _ f z inj cnt v (e v hv) (d v hv) j y
    · simp [scores_vanish i r c f y]
  apply critical_line (score i r c) nd s k p (by omega : 2 ≤ 4*l.length+7)
    (scores_parity i r c f h) _ (scores_ends i r c h)
    (fun j v hv => (g j v hv).1) (fun j v hv => (g j v hv).2)
  intro j
  apply (scores_degree i r c b j).trans
  omega

#print axioms unique_score
end
end Passive.MomentSplit.Jet
