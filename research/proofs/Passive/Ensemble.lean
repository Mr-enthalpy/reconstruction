import Passive.Sixth

/-! Data from an ensemble whose recurrence coefficient need not be
constant. The same atom determines its z and η in every matrix entry. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Boundary
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M : Table}
def phi (u : ℝ) := u*(1-u)
def atom (x z : ℝ) (i j : ℕ) := p x z (i+1)*p x z (j+1)

structure Ensemble (n : ℕ) (M : Table) (w z x : ι → ℝ) : Prop where
  weight : ∀ a, 0 ≤ w a
  support : ∀ a, |z a| ≤ 1/2
  power : ∀ a, 0 ≤ x a ∧ x a ≤ 1/4
  data : ∃ T : ℕ → ℝ, ∀ i r, i+r < n →
    M i (i+r) = (∑ a, w a * atom (x a) (z a) i (i+r)) + T r

def band (M : Table) (i : ℕ) := jump M i 0 - jump M i 2 - jump M (i+1) 0
def spread (w x : ι → ℝ) (v : ℝ) := ∑ a, w a * (x a-v)^2

theorem band_zero (M : Table) : band M 0 = signal M := by
  norm_num [signal,band,jump,diff]
  ring

theorem Ensemble.a (h : Ensemble n M w z x) (hn : 2 ≤ n) :
    anchor M = ∑ a, w a*(1-(z a)^2) := by
  obtain ⟨T,t⟩ := h.data
  rw [anchor,show M 0 0 = _ from t 0 0 (by omega),show M 1 1 = _ from t 1 0 (by omega),
    add_sub_add_right_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp [atom,p]
  ring

theorem Ensemble.j (h : Ensemble n M w z x) {i r : ℕ} (b : i+3+r < n) :
    jump M i r = ∑ a, w a * ((x a)^i * phi (x a) * p (x a) (z a) (r+1)) := by
  obtain ⟨T,t⟩ := h.data
  have d (k : ℕ) (hk : k+2+r < n) :
      diff M k r = (∑ a, w a * ((x a)^(k+1)*p (x a) (z a) (r+1))) + T r - T (r+2) := by
    unfold diff
    rw [t (k+1) r (by omega),show k+2+r = k+(r+2) by omega,t k (r+2) (by omega)]
    simp_rw [← single (i := k),diff,show k+2+r = k+(r+2) by omega,
      mul_sub,sum_sub_distrib]
    unfold atom
    ring
  unfold jump
  rw [d i (by omega),d (i+1) (by omega),sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  unfold phi
  rw [pow_succ _ (i+1),pow_succ _ i]
  ring

theorem Ensemble.b (h : Ensemble n M w z x) {i : ℕ} (b : i+5 < n) :
    band M i = ∑ a, w a * ((x a)^i * phi (x a) * (1-(z a)^2)) := by
  rw [band,h.j (by omega),h.j (by omega),h.j (by omega),← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp [p,pow_succ]
  ring

theorem gap {s : ℝ} (hz : |s| ≤ 1/2) : 3/4 ≤ 1-s^2 ∧ 1-s^2 ≤ 1 := by
  have t := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at t
  constructor <;> nlinarith

theorem phi_bound {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1/4) : 0 ≤ phi u ∧ phi u ≤ 1/4 := by
  unfold phi
  constructor <;> nlinarith [h.1,h.2]

#print axioms Ensemble.a
#print axioms Ensemble.j
#print axioms Ensemble.b
end
end Passive.MomentSplit
