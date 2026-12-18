import Passive.FactorRows

/-! Two ways to enforce equal values at 0 and 1 using only the
available entries. The gain bounds depend on the roots, not the table. -/
namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M N : Table} {e : ℝ}

def safe (l : List ℝ) := ∀ v ∈ l, 0 ≤ v ∧ v ≤ (1:ℝ)/4
def ratio (l k : List ℝ) := slope (l++l) / roots k 1
def balance (l k : List ℝ) (m : Table) :=
  roots (l++l) 0 * anchor m + tilt (l++l) 0 m - ratio l k * tilt (0::k) 0 m
def budget (l k : List ℝ) :=
  2*|roots (l++l) 0| + cost (l++l) + |ratio l k| * cost (0::k)
def loss (w x : ι → ℝ) (l : List ℝ) := ∑ i, w i * roots l (x i)^2
def supported (w x : ι → ℝ) (l : List ℝ) := ∀ i, 0 < w i → x i ∈ l

theorem safe.ends {l : List ℝ} (h : safe l) :
    0 < roots l 1 ∧ |roots l 0| ≤ roots l 1 := by
  induction l with
  | nil => simp [roots]
  | cons v l ih =>
    have hv := h v (by simp)
    obtain ⟨a,b⟩ := ih (fun u hu => h u (by simp [hu]))
    rw [roots,roots,abs_mul,zero_sub,abs_neg,abs_of_nonneg hv.1]
    exact ⟨mul_pos (by linarith [hv.2]) a,
      mul_le_mul (by linarith [hv.2]) b (abs_nonneg _) (by linarith [hv.2])⟩

theorem safe.double {l : List ℝ} (h : safe l) : safe (l++l) := by
  simpa [safe] using h

theorem safe.ratio_bounds {l : List ℝ} (h : safe l) :
    0 ≤ ratio l (l++l) ∧ ratio l (l++l) ≤ 1 := by
  have p := h.double.ends.1
  have k := pow_le_pow_left₀ (abs_nonneg _) h.ends.2 2
  rw [sq_abs] at k
  rw [ratio,le_div_iff₀ p,div_le_iff₀ p,slope,roots_append,roots_append]
  constructor <;> nlinarith [sq_nonneg (roots l 0)]

theorem Ensemble.balance_eq (h : Ensemble n M w z x) (l k : List ℝ)
    (hk : safe k) (b : 2*l.length+4 ≤ n) (c : k.length+5 ≤ n) :
    balance l k M =
      ∑ i, w i * ((1-(z i)^2) * (roots l (x i)^2 - ratio l k * x i * roots k (x i))) := by
  have r : ratio l k * roots k 1 = slope (l++l) :=
    div_mul_cancel₀ _ hk.ends.1.ne'
  rw [balance,h.a (by omega),h.tilt_eq (l++l) (by simp;omega),h.tilt_eq (0::k) (by simp;omega),
    mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pow_zero,one_mul,remnant,show slope (0::k) = roots k 1 by simp [slope,roots],roots,← r,
    roots_append]
  ring

theorem Close.balance_err (h : Close n M N e) (l k : List ℝ)
    (b : 2*l.length+4 ≤ n) (c : k.length+5 ≤ n) :
    |balance l k M-balance l k N| ≤ budget l k * e := by
  have a := h.anchor_err (by omega)
  have f := (h.factor_err (l++l) (i := 0) (by simp;omega)).2
  have g := (h.factor_err (0::k) (i := 0) (by simp;omega)).2
  rw [show balance l k M-balance l k N = (roots (l++l) 0 * (anchor M-anchor N) +
    (tilt (l++l) 0 M-tilt (l++l) 0 N))-ratio l k*(tilt (0::k) 0 M-tilt (0::k) 0 N) by
    unfold balance; ring]
  refine (abs_sub ..).trans (le_trans (add_le_add (abs_add_le ..) le_rfl) ?_)
  rw [abs_mul,abs_mul (ratio l k),budget]
  linarith [mul_le_mul_of_nonneg_left a (abs_nonneg (roots (l++l) 0)),
    mul_le_mul_of_nonneg_left g (abs_nonneg (ratio l k))]

theorem Ensemble.balance_zero (h : Ensemble n M w z x) {l k : List ℝ}
    (hk : safe k) (b : 2*l.length+4 ≤ n) (c : k.length+5 ≤ n)
    (u : supported w x l) (s : ∀ t ∈ l, t ∈ k) : balance l k M = 0 := by
  rw [h.balance_eq l k hk b c]
  apply sum_eq_zero
  intro i _
  rcases (h.weight i).eq_or_lt with g|g
  · simp [← g]
  · simp [(roots_zero _ _).mpr (u i g),(roots_zero _ _).mpr (s _ (u i g))]

theorem Ensemble.test_sq (h : Ensemble n M w z x) (l : List ℝ) (b : 2*l.length+4 ≤ n) :
    test (l++l) 0 M = ∑ i, w i * phi (x i) * roots l (x i)^2 := by
  rw [h.test_eq (l++l) (by simp;omega)]
  apply sum_congr rfl
  intro i _
  rw [roots_append]
  ring

#print axioms Ensemble.balance_eq
#print axioms Close.balance_err
#print axioms Ensemble.balance_zero
end
end Passive.MomentSplit
