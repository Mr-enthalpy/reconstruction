import Passive.NodeGrid

namespace Passive.Nodes
noncomputable section
open Real Finset
variable {n k m j l : ℕ} {L C : ℝ} {v : Fin n → ℂ}
abbrev Balls := ℂ → ℝ → ℝ

def sampled (v : Fin n → ℂ) (μ : Balls) :=
  ∀ z, ‖z‖ ≤ 1 → ∀ u, 0 < u →
    ArcSample n (fun i => if ‖z-v i‖ ≤ radius u then 1 else 0) (μ z u)

def combined (k m : ℕ) (μ ν : Balls) : Balls :=
  fun z u => k*μ z u + m*ν z u

theorem grid_gap {μ : Balls} (hn : n ≤ k+1) (hl : 0 < L)
    (box : ∀ i, ‖v i‖ ≤ 1) (g : sampled v μ)
    (small : ∀ i, (k:ℝ)*μ (v i) L < 1/2) : separated (radius L) v := by
  intro i j ne
  by_contra! close
  let hit := fun a => if ‖v i-v a‖ ≤ radius L then (1:ℝ) else 0
  have h : 2 ≤ ∑ a, hit a := by
    have e : hit i = 1 := by simp [hit,(rpos L).le]
    have w : hit j = 1 := if_pos close.le
    have u := single_le_sum (f := hit) (fun l _ => by unfold hit; split <;> norm_num)
      (mem_erase.mpr ⟨ne,mem_univ j⟩ : j ∈ univ.erase i)
    rw [← sum_erase_add _ hit (mem_univ i)]
    linarith
  have p := g (v i) (box i) L hl
  have upper : (∑ a, hit a) - n*μ (v i) L ≤ 1 := (abs_le.mp (discrepancy p)).2
  have b : (n:ℝ) ≤ 2*(k:ℝ) := by
    have u : i.val ≠ j.val := fun e => ne (Fin.ext e.symm)
    exact_mod_cast (show n ≤ 2*k by omega)
  linarith [mul_le_mul_of_nonneg_right b p.1,small i]

theorem joined {s : Fin j → ℝ} {q : Fin l → ℂ}
    (a : separated (radius L) (fun i => -(s i:ℂ))) (b : separated (radius L) q)
    (box : ∀ i, ‖(s i:ℂ)‖ ≤ 1/4) (unit : ∀ i, ‖q i‖ = 1)
    (h : radius L ≤ 3/4) : separated (radius L) (nodes s q) := by
  have gap (i) (j) : radius L ≤ ‖q j - (-(s i:ℂ))‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_neg,unit]
    linarith [box i]
  rintro (i|i) (j|j) ne
  · exact a i j (fun e => ne (congrArg _ e))
  · rw [norm_sub_rev]
    exact gap i j
  · exact gap j i
  · exact b i j (fun e => ne (congrArg _ e))

structure Grid (k m : ℕ) (s : Fin j → ℝ) (q : Fin l → ℂ) (μ ν : Balls) : Prop where
  size : (j = k ∧ l = m+1) ∨ (j = k+1 ∧ l = m)
  box : ∀ i, ‖(s i:ℂ)‖ ≤ 1/4
  unit : ∀ i, ‖q i‖ = 1
  line : sampled (fun i => -(s i:ℂ)) μ
  circle : sampled q ν

variable {s : Fin j → ℝ} {q : Fin l → ℂ} {μ ν : Balls}

theorem Grid.gaps (g : Grid k m s q μ ν) (hl : 0 < L) (hr : radius L ≤ 3/4)
    (hc : C*exp (-L) < 1/2)
    (h : ∀ z, ‖z‖ ≤ 1 → Profile C (combined k m μ ν z)) :
    separated (radius L) (nodes s q) := by
  have b (i) : ‖-(s i:ℂ)‖ ≤ 1 := by rw [norm_neg]; linarith [g.box i]
  have y (i) := (g.unit i).le
  have e := g.size
  have small (z) (hz : ‖z‖ ≤ 1) : (k:ℝ)*μ z L + m*ν z L < 1/2 :=
    ((h z hz).box L hl).2.trans_lt hc
  refine joined (grid_gap (k := k) (by omega) hl b g.line ?_)
    (grid_gap (k := m) (by omega) hl y g.circle ?_) g.box g.unit hr
  · intro i
    exact lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (g.circle _ (b i) L hl).1)) (small _ (b i))
  · intro i
    exact lt_of_le_of_lt (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (g.line _ (y i) L hl).1)) (small _ (y i))

theorem Grid.error (g : Grid k m s q μ ν) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    |count (nodes s q) z u - combined k m μ ν z u| ≤ 3 := by
  have a := g.line z hz u hu
  have b := g.circle z hz u hu
  rw [count,Fintype.sum_sum_type,combined,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  rcases g.size with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (add_le_add (discrepancy a) (extra b)).trans (by norm_num)
  · exact (add_le_add (extra a) (discrepancy b)).trans (by norm_num)

#print axioms Grid.gaps
#print axioms Grid.error
end
end Passive.Nodes
