import Passive.Seven
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt

namespace Passive.MomentSplit
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M N : Table} {v e : ℝ}

def secondTest (M : Table) (v : ℝ) := jump M 2 0-2*v*jump M 1 0+v^2*jump M 0 0
def firstTest (M : Table) (v : ℝ) := band M 0-phi v*anchor M

theorem Ensemble.moments (h : Ensemble n M w z x) (hn : 6 ≤ n) (v : ℝ) :
    firstTest M v = ∑ a, w a * ((1-(z a)^2)*(phi (x a)-phi v)) ∧
    secondTest M v = ∑ a, w a * phi (x a) * (x a-v)^2 := by
  constructor
  · rw [firstTest,h.b (by omega),h.a (by omega),mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    ring
  · rw [secondTest,h.j (by omega),h.j (by omega),h.j (by omega)]
    simp only [Boundary.p,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring

theorem per_atom {s u : ℝ} (hz : |s| ≤ 1/2) (hu : 0 ≤ u ∧ u ≤ 1/4)
    (hv : 0 ≤ v ∧ v ≤ 1/4) :
    (u-v)^2 ≤ 6*phi u* |u-v| - 3*v*((1-s^2)*(phi u-phi v)) := by
  have g := gap hz
  have l : 3/8 ≤ (1-s^2)*(1-u-v) := by
    linarith [mul_le_mul g.1 (by linarith [hu.2,hv.2] : 1/2 ≤ 1-u-v)
      (by norm_num) (by linarith [g.1])]
  have r : (1-s^2)*(1-u-v) ≤ 1 :=
    (mul_le_of_le_one_right (by linarith [g.1]) (by linarith [hu.1,hv.1])).trans g.2
  rw [show phi u-phi v = (1-u-v)*(u-v) by unfold phi;ring]
  rcases le_total v u with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    have h : u-v ≤ 6*phi u - 3*v*((1-s^2)*(1-u-v)) := by
      unfold phi
      nlinarith [hu.1,hu.2,hv.1,mul_le_mul_of_nonneg_left r hv.1]
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a)]
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    have h : v-u ≤ 6*phi u + 3*v*((1-s^2)*(1-u-v)) := by
      linarith [hu.1,hv.1,(phi_bound hu).1,mul_le_mul_of_nonneg_left l hv.1]
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a)]

theorem six_spread (h : Ensemble n M w z x) (hn : 6 ≤ n) (hv : 0 ≤ v ∧ v ≤ 1/4) :
    spread w x v ≤ 6*√(jump M 0 0 * secondTest M v) - 3*v*firstTest M v := by
  let a := fun i => w i * phi (x i)
  have pos : ∀ i, 0 ≤ a i := fun i => mul_nonneg (h.weight _) (phi_bound (h.power _)).1
  have j : jump M 0 0 = ∑ i, a i := by
    rw [h.j (by omega)]
    simp [a, Boundary.p]
  have test := h.moments hn v
  have cs : ∑ i, a i * |x i-v| ≤ √(jump M 0 0 * secondTest M v) := by
    have u := sum_mul_sq_le_sq_mul_sq univ (fun i => √(a i)) (fun i => √(a i)* |x i-v|)
    simp only [← mul_assoc,← pow_two, mul_pow, sq_sqrt (pos _),sq_abs] at u
    rw [j,test.2]
    exact Real.le_sqrt_of_sq_le u
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left cs (show (0:ℝ) ≤ 6 by norm_num)) le_rfl)
  rw [test.1,spread,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  unfold a
  linarith [mul_le_mul_of_nonneg_left (per_atom (h.support i) (h.power i) hv) (h.weight i)]

theorem exact_six (h : Ensemble n M w z x) (hn : 6 ≤ n) (hv : 0 ≤ v ∧ v ≤ 1/4) :
    (firstTest M v = 0 ∧ secondTest M v = 0) ↔ ∀ i, 0 < w i → x i = v := by
  constructor
  · rintro ⟨a,b⟩
    have k := six_spread h hn hv
    simp [a,b,spread] at k
    intro i hi
    have t := single_le_sum (f := fun l => w l*(x l-v)^2)
      (fun l _ => mul_nonneg (h.weight l) (sq_nonneg _)) (mem_univ i)
    by_contra ne
    exact (mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))).not_ge (t.trans k)
  · intro he
    rw [(h.moments hn v).1,(h.moments hn v).2]
    constructor <;> apply sum_eq_zero <;> intro i _ <;>
      rcases (h.weight i).eq_or_lt with u|u
    all_goals first | simp [← u] | simp [he i u]

#print axioms six_spread
#print axioms exact_six
end
end Passive.MomentSplit
