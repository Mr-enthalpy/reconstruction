import Passive.Blind

/-! An alternating subsequence argument, ignoring all zero coefficients. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset

inductive Chain (g : ℝ[X]) : ℕ → ℕ → Prop where
  | start {j} (h : g.coeff j ≠ 0) (first : ∀ i < j, g.coeff i = 0) : Chain g 0 j
  | next {n i j} (prev : Chain g n i) (lt : i < j)
      (flip : g.coeff i * g.coeff j < 0) : Chain g (n+1) j

variable {g : ℝ[X]} {n i j : ℕ} {v : ℝ}

theorem Chain.last (h : Chain g n j) : g.coeff j ≠ 0 := by
  cases h with
  | start h _ => exact h
  | next _ _ e => intro q; simp [q] at e

theorem Chain.count (h : Chain g n j) :
    n+1 ≤ (g.support.filter fun t => t ≤ j).card := by
  induction h with
  | @start j h _ =>
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_support_iff.mpr h,le_rfl⟩⟩
  | @next n i j prev lt flip ih =>
    have b : (g.support.filter fun t => t ≤ i) ⊂ (g.support.filter fun t => t ≤ j) := by
      refine ⟨fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans lt.le⟩,?_⟩
      intro bad
      have mem : j ∈ g.support.filter (fun t => t ≤ j) := mem_filter.mpr ⟨mem_support_iff.mpr (Chain.next prev lt flip).last,le_refl j⟩
      exact lt.not_ge (mem_filter.mp (bad mem)).2
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card b))

theorem cross (a : 0 < v) (b : i < j) (nz : g.coeff i ≠ 0)
    (f : g.coeff i * g.coeff j ≤ 0) :
    ∃ t, i < t ∧ t ≤ j ∧ 0 < g.coeff i * ((X-C v)*g).coeff t := by
  by_contra! bad
  have h (k : ℕ) (lo : i ≤ k) (hi : k ≤ j) : 0 < g.coeff i*g.coeff k := by
    induction k,lo using Nat.le_induction with
    | base => exact mul_self_pos.mpr nz
    | succ k hk ih =>
      have t := bad (k+1) (by omega) hi
      rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at t
      have q := ih (by omega)
      exact pos_of_mul_pos_right (show 0 < v*(g.coeff i*g.coeff (k+1)) by
        linarith only [q,t]) a.le
  exact f.not_gt (h j b.le le_rfl)

theorem link {a b c : ℝ} (h : a*b < 0) (t : a*c > 0) : b*c < 0 := by
  have q := mul_neg_of_neg_of_pos h t
  exact neg_of_mul_neg_right (show (a*a)*(b*c) < 0 by linarith only [q]) (mul_self_nonneg _)

theorem Chain.shift (h : Chain g n j) (a : 0 < v) :
    ∃ t ≤ j, Chain ((X-C v)*g) n t ∧ g.coeff j * ((X-C v)*g).coeff t < 0 := by
  induction h with
  | @start j h first =>
    have f (i : ℕ) (b : i ≤ j) : ((X-C v)*g).coeff i = -v * g.coeff i := by
      rw [sub_mul,coeff_sub,coeff_C_mul]
      cases i with
      | zero => rw [coeff_X_mul_zero];ring
      | succ i => rw [coeff_X_mul,first i b];ring
    have q : g.coeff j * ((X-C v)*g).coeff j < 0 := by
      rw [f j le_rfl]
      linarith only [mul_pos a (mul_self_pos.mpr h)]
    exact ⟨j,le_rfl,.start (by intro e; simp [e] at q)
      (fun i hi => by rw [f i hi.le,first i hi,mul_zero]),q⟩
  | next prev lt flip ih =>
    obtain ⟨u,hu,chain,sign⟩ := ih
    obtain ⟨t,lo,hi,pos⟩ := cross a lt prev.last flip.le
    exact ⟨t,hi,.next chain (hu.trans_lt lo) (link sign pos),link flip pos⟩

theorem Chain.extend (h : Chain g n j) (a : 0 < v) :
    ∃ t, Chain ((X-C v)*g) (n+1) t := by
  obtain ⟨u,hu,chain,sign⟩ := h.shift a
  have b : j < g.natDegree+1 := Nat.lt_succ_of_le (le_natDegree_of_ne_zero h.last)
  obtain ⟨t,lo,_,pos⟩ := cross a b h.last (by rw [coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_self _),mul_zero])
  exact ⟨t,.next chain (hu.trans_lt lo) (link sign pos)⟩

theorem Chain.product (h : Chain g n j) (l : List ℝ) (a : ∀ v ∈ l, 0 < v) :
    ∃ t, Chain (poly l * g) (n+l.length) t := by
  induction l with
  | nil => exact ⟨j,by simpa [poly]⟩
  | cons v l ih =>
    obtain ⟨t,q⟩ := ih (fun y hy => a y (by simp [hy]))
    rw [poly,mul_assoc,List.length_cons,← Nat.add_assoc]
    exact q.extend (a v (by simp))

#print axioms Chain.product
end
end Passive.MomentSplit.Jet
