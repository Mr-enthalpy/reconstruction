import Passive.Distance

/-! A family of tail constraints at the critical window. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Real
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w z x : ι → ℝ} {p y u : κ → ℝ}
  {n : ℕ} {M N : Table} {e : ℝ} {l : List ℝ}

def tailMass (w x : ι → ℝ) (r : ℝ) := ∑ i, if x i ≤ r then w i else 0

theorem Ensemble.tail (h : Ensemble n M w z x) (s : safe l) {r : ℝ} (a : 0 ≤ r)
    (b : 2*l.length+4 ≤ n) :
    3/4*r*loss w x l ≤ 3/4*r*tailMass w x r + test (l++l) 0 M := by
  rw [loss,tailMass,h.test_sq _ b,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next =>
    have t := pow_le_pow_left₀ (abs_nonneg _) (roots_small s (h.power i)) 2
    rw [sq_abs,one_pow] at t
    have v := mul_le_of_le_one_right (h.weight i) t
    exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 3/4*r)).trans
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (h.weight i) (phi_bound (h.power i)).1) (sq_nonneg _)))
  next hi =>
    have f : 3/4*r ≤ phi (x i) := by
      unfold phi
      nlinarith [(h.power i).1,(h.power i).2]
    linarith only [mul_le_mul_of_nonneg_right f
      (mul_nonneg (h.weight i) (sq_nonneg (roots l (x i))))]

theorem tail_near (h : Ensemble n M w z x) (g : Ensemble n N p y u)
    (s : safe l) (b : 2*l.length+4 ≤ n)
    (f : supported p u l) (c : Close n M N e) {r : ℝ} (a : 0 < r) :
    loss w x l ≤ tailMass w x r + (cost (l++l) * e)/(3/4*r) := by
  have d := (c.factor_err (l++l) (i := 0) (by simp;omega)).1
  rw [g.test_zero b (fun i hi => List.mem_cons_of_mem _ (f i hi)),sub_zero] at d
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [h.tail s a.le b,le_abs_self (test (l++l) 0 M)]

/-- Deterministic scalar step in the reverse bound. Given a common lower
bound L on the upper envelope, either a fixed off-support mass of order e
suffices, or the near-zero atom and tangent remainder fit the budget. -/
theorem choose_atom {D : ℝ → ℝ} {L r₀ C : ℝ}
    (he : 0 < e) (hl : 0 < L) (hc : 1 ≤ C) (bound : L^2 ≤ e)
    (h : ∀ r, 0 < r → r ≤ r₀ → L ≤ D r + e/r) :
    r₀*L ≤ 2*e ∨ ∃ r t : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < t ∧
      4*C*t = L ∧ t ≤ D r ∧ C*(t^2+t*r) ≤ e := by
  by_cases b : r₀*L ≤ 2*e
  · exact Or.inl b
  right
  have cp : 0 < C := by linarith
  let r := 2*e/L
  let t := L/(4*C)
  have rp : 0 < r := by unfold r; positivity
  have rb : r ≤ r₀ := (div_le_iff₀ hl).mpr (by linarith)
  have tp : 0 < t := by unfold t; positivity
  have te : 4*C*t = L := by unfold t; field_simp
  have re : r*L = 2*e := div_mul_cancel₀ _ hl.ne'
  have er : e/r = L/2 := (div_eq_iff rp.ne').mpr (by linarith)
  have v := h r rp rb
  refine ⟨r,t,rp,rb,tp,te,?_,?_⟩
  · nlinarith
  have tx : t ≤ L := by nlinarith
  have q := mul_le_mul_of_nonneg_left tx hl.le
  linarith only [re,bound,q,he,congrArg (fun y => y*r) te,congrArg (fun y => y*t) te]

#print axioms tail_near
#print axioms choose_atom
end
end Passive.MomentSplit
