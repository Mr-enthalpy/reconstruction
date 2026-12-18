import Passive.Jet

/-! Uniqueness of the first-order test in the anti-diagonal coordinates. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Polynomial Finset
variable {f P : ℝ[X]} {l : List ℝ} {m : ℕ}

theorem degree_kill (nz : P ≠ 0) (gap : eval 0 P ≠ eval 1 P)
    (dv : P ∣ f) (b : f.natDegree ≤ P.natDegree) (e : eval 0 f = eval 1 f) :
    f = 0 := by
  obtain ⟨a,rfl⟩ := dv
  by_cases q : a = 0
  · simp [q]
  rw [natDegree_mul nz q] at b
  have ac := eq_C_of_natDegree_eq_zero (show a.natDegree = 0 by omega)
  rw [ac,eval_mul,eval_mul,eval_C,eval_C] at e
  have t : a.coeff 0 = 0 := by
    by_contra u
    exact gap (mul_right_cancel₀ u e)
  rw [ac,t,map_zero,mul_zero]

theorem at_most_two (p : 0 < eval 0 P) (q : eval 0 P < eval 1 P)
    (dv : P ∣ f) (b : f.natDegree ≤ P.natDegree+2)
    (u : eval 0 f = 0) (v : eval 1 f = 0) :
    ∃ c : ℝ, f = C c * (X*(1-X)*P) := by
  obtain ⟨a,rfl⟩ := dv
  rw [eval_mul] at u v
  have z := (mul_eq_zero.mp u).resolve_left p.ne'
  have t := (mul_eq_zero.mp v).resolve_left (p.trans q).ne'
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr (show a.IsRoot 0 from z)
  rw [map_zero,sub_zero,eval_mul,eval_X,one_mul] at t
  obtain ⟨h,rfl⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from t)
  rw [map_zero,sub_zero,map_one] at b ⊢
  by_cases ne : h = 0
  · exact ⟨0,by simp [ne]⟩
  have np : P ≠ 0 := by rintro rfl; simp at p
  have n1 : (X-1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have d1 : (X-1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  rw [natDegree_mul np (mul_ne_zero X_ne_zero (mul_ne_zero n1 ne)),
    natDegree_mul X_ne_zero (mul_ne_zero n1 ne),natDegree_mul n1 ne,d1,natDegree_X] at b
  refine ⟨-(h.coeff 0),?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)]
  rw [map_neg]
  ring

def parity (F : ℕ → ℝ[X]) (m : ℕ) :=
  ∀ i < 2, (∑ s ∈ range m, if s%2 = i then eval 0 (F s) else 0) = 0

theorem parity.head {F : ℕ → ℝ[X]} (h : parity F m) (hm : 2 ≤ m)
    (t : ∀ s, 2 ≤ s → F s = 0) {i : ℕ} (hi : i < 2) : eval 0 (F i) = 0 := by
  have e := h i hi
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),if_pos (Nat.mod_eq_of_lt hi)] at e
  · exact e
  · intro s _ hs
    split
    next g => rw [t s (by omega),eval_zero]
    next => rfl

theorem critical_line (F : ℕ → ℝ[X]) (nd : l.Nodup) (s : safe l)
    (k : 1 ≤ l.length) (p : 0 ∉ l) (hm : 2 ≤ m) (h : parity F m)
    (b : ∀ j, (F j).natDegree ≤ 2*l.length + 2 - j)
    (e : ∀ j, eval 0 (F j) = eval 1 (F j))
    (z : ∀ j v, v ∈ l → eval v (F j) = 0)
    (d : ∀ j v, v ∈ l → eval v (derivative (F j)) = 0) :
    ∃ c : ℝ, F 0 = C c * (X*(1-X)*poly l^2) ∧ ∀ j, 0 < j → F j = 0 := by
  obtain ⟨u,v⟩ := endpoints s k p
  have ndg : (poly l^2).natDegree = 2*l.length := by rw [natDegree_pow,size]
  have tail : ∀ j, 2 ≤ j → F j = 0 := by
    intro j hj
    exact degree_kill (pow_ne_zero _ (nonzero l)) v.ne (repeated nd (z j) (d j))
      (by rw [ndg]; have := b j; omega) (e j)
  have fact (j : ℕ) (hj : j < 2) := at_most_two u v (repeated nd (z j) (d j))
    (by rw [ndg]; have := b j; omega) (h.head hm tail hj) ((e j).symm.trans (h.head hm tail hj))
  obtain ⟨c,t⟩ := fact 0 (by decide)
  refine ⟨c,t,?_⟩
  intro j hj
  by_cases gt : 2 ≤ j
  · exact tail _ gt
  obtain ⟨a,f⟩ := fact j (by omega)
  by_cases an : a = 0
  · simp [f,an]
  have g := b j
  have ne : (1-X : ℝ[X]) ≠ 0 := by
    rw [← neg_sub X 1,neg_ne_zero]
    simpa using X_sub_C_ne_zero (1 : ℝ)
  have g1 : (1-X : ℝ[X]).natDegree = 1 := by
    rw [← neg_sub X 1,natDegree_neg]
    simpa using natDegree_X_sub_C (1 : ℝ)
  rw [f,natDegree_C_mul an,natDegree_mul (mul_ne_zero X_ne_zero ne)
    (pow_ne_zero _ (nonzero l)),natDegree_mul X_ne_zero ne,natDegree_X,g1,ndg] at g
  omega

#print axioms critical_line
end
end Passive.MomentSplit.Jet
