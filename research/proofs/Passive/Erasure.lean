import Passive.Signs

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : List ℝ} {i r : ι → ℕ} {c : ι → ℝ}

def distinct (i r : ι → ℕ) := ∀ a b, i a = i b → r a = r b → a = b
def missing (i r : ι → ℕ) (k : ℕ) := ∃ j ≤ 2*k+1,
  (∀ a, i a = j → r a ≠ 2) ∨ (∀ a, i a = j+1 → r a ≠ 0)

theorem lag (i r : ι → ℕ) (c : ι → ℝ) (s j : ℕ) :
    (score i r c s).coeff (j+1) =
    -(∑ a, if i a = j ∧ r a = s+2 then c a else 0) := by
  rw [score,coeff_sub,coeff_C,if_neg (by omega),zero_sub,finset_sum_coeff]
  congr 1
  apply sum_congr rfl
  intro a _
  split
  next h => simp [h,eq_comm]
  next h => simp [h]

theorem one_lag (h : distinct i r) (a : ι) (b : 2 ≤ r a) :
    (score i r c (r a-2)).coeff (i a+1) = -c a := by
  rw [lag,Nat.sub_add_cancel b,sum_eq_single a]
  · simp
  · intro y _ ne
    exact if_neg (fun q => ne (h _ _ q.1 q.2))
  · simp

theorem outer (h : distinct i r) (tail : ∀ j, 0 < j → score i r c j = 0)
    (a : ι) (b : 2 < r a) : c a = 0 := by
  have q := one_lag (c := c) h a (by omega)
  rw [tail _ (by omega),coeff_zero] at q
  simpa using q.symm

theorem anti (i r : ι → ℕ) (c : ι → ℝ) {s : ℕ} (h : eval 0 (score i r c s) = 0) :
    (∑ a, if 2*i a+r a = s then c a else 0) = 0 := by
  simpa only [score_eval,zero_mul,sub_zero] using h

theorem erased (h : distinct i r) (tail : ∀ j, 0 < j → score i r c j = 0)
    {j : ℕ} (q : (∀ a, i a = j → r a ≠ 2) ∨ (∀ a, i a = j+1 → r a ≠ 0)) :
    (score i r c 0).coeff (j+1) = 0 := by
  rw [lag,neg_eq_zero]
  rcases q with f|f
  · exact sum_eq_zero fun a _ => if_neg (fun g => f a g.1 g.2)
  refine Eq.trans (sum_congr rfl ?_) (anti i r c (s := 2*(j+1))
    (by rw [tail _ (by omega),eval_zero]))
  intro a _
  by_cases t : 2 < r a
  · simp [outer h tail a t]
  have : r a ≠ 0 ∨ i a ≠ j+1 := by
    by_cases g : i a = j+1
    · exact Or.inl (f a g)
    · exact Or.inr g
  split_ifs <;> first | rfl | omega

theorem zero_coeff (h : distinct i r) (z : ∀ j, score i r c j = 0) :
    ∀ a, c a = 0 := by
  have f (a : ι) (b : 2 ≤ r a) : c a = 0 := by
    have e := one_lag (c := c) h a b
    rw [z,coeff_zero] at e
    simpa using e.symm
  intro a
  by_cases t : 2 ≤ r a
  · exact f a t
  have g := anti i r c (s := 2*i a+r a) (by rw [z,eval_zero])
  rw [sum_eq_single a] at g
  · simpa using g
  · intro y _ ne
    by_cases b : 2 ≤ r y
    · simp [f _ b]
    exact if_neg (fun e => ne (h y a (by omega) (by omega)))
  · simp

theorem no_annihilator (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : 4*l.length+7 ≤ Fintype.card κ)
    (h : stationary r c) (distinctEntries : distinct i r) (cut : missing i r l.length)
    (e : ∀ v ∈ l, ∀ j, (∑ a, c a * atom v (z j) (i a) (i a+r a)) = 0)
    (d : ∀ v ∈ l, ∀ j, (∑ a, c a * atomStep v (z j) (i a) (i a+r a) 0) = 0) :
    ∀ a, c a = 0 := by
  obtain ⟨u,head,tail⟩ := unique_score i r c b nd s k p z inj cnt h e d
  obtain ⟨j,bj,m⟩ := cut
  have q := erased distinctEntries tail m
  rw [head,coeff_C_mul] at q
  have pos (v : ℝ) (hv : v ∈ l) : 0 < v :=
    lt_of_le_of_ne (s v hv).1 (by rintro rfl;contradiction)
  have zero := (mul_eq_zero.mp q).resolve_right (active l pos j bj)
  apply zero_coeff distinctEntries
  intro t
  cases t with
  | zero => simp [head,zero]
  | succ t => exact tail _ (by omega)

#print axioms no_annihilator
end
end Passive.MomentSplit.Jet
