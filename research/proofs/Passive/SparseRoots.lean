import Passive.Variation

namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset
variable {l : List ℝ} {f g : ℝ[X]}

theorem extra (nz : eval 0 g ≠ 0) (h : eval 0 g * eval 1 g < eval 0 g * eval 0 g) :
    ∃ j, Chain g 1 j := by
  have u : g.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have q : ∃ j, g.coeff 0 * g.coeff j < 0 := by
    by_contra! bad
    have t := single_le_sum (s := g.support) (f := fun j => g.coeff 0 * g.coeff j)
      (fun j _ => bad j) (mem_support_iff.mpr u)
    have e : eval 1 g = ∑ j ∈ g.support, g.coeff j := by
      simp only [eval_eq_sum,sum_def,one_pow,mul_one]
    rw [← mul_sum,← e,coeff_zero_eq_eval_zero] at t
    exact h.not_ge (by simpa only [coeff_zero_eq_eval_zero] using t)
  obtain ⟨j,hj⟩ := q
  have b : 0 < j := Nat.pos_of_ne_zero (by
    intro r
    rw [r] at hj
    exact (mul_self_nonneg _).not_gt hj)
  exact ⟨j,.next (.start u (by simp)) b hj⟩

theorem sparse_roots (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : ∀ v ∈ l, eval v f = 0) (h : eval 0 f = eval 1 f) (u : eval 0 f ≠ 0) :
    l.length + 2 ≤ f.support.card := by
  obtain ⟨g,rfl⟩ := simple nd z
  rw [eval_mul,eval_mul] at h
  rw [eval_mul] at u
  have nz : eval 0 g ≠ 0 := right_ne_zero_of_mul u
  have q := (endpoints s k p).2
  rw [eval_pow,eval_pow] at q
  have r : eval 0 (poly l) < eval 1 (poly l) := by
    have b : 0 < eval 1 (poly l) := by rw [evaluate]; exact s.ends.1
    nlinarith
  have a : 0 < eval 1 (poly l) := by rw [evaluate]; exact s.ends.1
  have t : eval 0 g * eval 1 g < eval 0 g * eval 0 g := by
    apply lt_of_mul_lt_mul_left _ a.le
    linarith only [mul_lt_mul_of_pos_right r (mul_self_pos.mpr nz),
      congrArg (fun y => y*eval 0 g) h]
  obtain ⟨j,w⟩ := extra nz t
  have pos (v : ℝ) (hv : v ∈ l) : 0 < v :=
    lt_of_le_of_ne (s v hv).1 (by rintro rfl; contradiction)
  obtain ⟨m,chain⟩ := w.product l pos
  have b := chain.count.trans (card_le_card (filter_subset _ _))
  omega

variable {ι : Type} [Fintype ι] {i r : ι → ℕ} {c : ι → ℝ}

def positions (r : ι → ℕ) (d : ℕ) := univ.filter (fun a => r a = d)

theorem score_card (i r : ι → ℕ) (c : ι → ℝ) (t : ℕ) :
    (score i r c t).support.card ≤ (positions r (t+2)).card + 1 := by
  let S := (positions r (t+2)).image (fun a => i a + 1)
  have b : (score i r c t).support ⊆ insert 0 S := by
    intro j hj
    cases j with
    | zero => exact mem_insert_self _ _
    | succ j =>
      apply mem_insert_of_mem
      by_contra bad
      apply mem_support_iff.mp hj
      rw [lag,neg_eq_zero]
      refine sum_eq_zero fun a _ => if_neg ?_
      intro q
      exact bad (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,q.2⟩,by rw [q.1]⟩)
  exact (card_le_card b).trans ((card_insert_le 0 S).trans (Nat.add_le_add_right card_image_le 1))

theorem many (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (st : stationary r c) {t : ℕ} (z : ∀ v ∈ l, eval v (score i r c t) = 0)
    (u : eval 0 (score i r c t) ≠ 0) :
    l.length + 1 ≤ (positions r (t+2)).card := by
  have a := sparse_roots nd s k p z (scores_ends i r c st t) u
  have b := score_card i r c t
  omega

#print axioms sparse_roots
#print axioms many
end
end Passive.MomentSplit.Jet
