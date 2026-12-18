import Passive.Quantile
import Mathlib.Data.Nat.Choose.Bounds

/-! Positive determinant coefficients and the top product. The second
quantity in (8) is the *ratio* of Vandermonde integrals, before choose. -/
namespace Passive.Quantile
noncomputable section
open Finset Filter Real
open scoped Topology

variable {u : ℕ → ℝ} {n j : ℕ}

theorem leading (hu : ∀ i, 0 < u i) (mono : Antitone u)
    (s : Finset ℕ) (hs : s.card = j) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ range j, u i := by
  rw [← log_le_log_iff (prod_pos fun i _ => hu i) (prod_pos fun i _ => hu i),
    log_prod _ _ (fun i _ => (hu i).ne'), log_prod _ _ (fun i _ => (hu i).ne')]
  let g := fun i => log (u i) - log (u j)
  have a : ∑ i ∈ s, g i ≤ ∑ i ∈ s ∩ range j, g i := by
    rw [← sum_sdiff (inter_subset_left : s ∩ range j ⊆ s)]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro i hi
    obtain ⟨h,b⟩ := mem_sdiff.mp hi
    have e : j ≤ i := le_of_not_gt fun l => b (mem_inter.mpr ⟨h,mem_range.mpr l⟩)
    exact sub_nonpos.mpr (log_le_log (hu i) (mono e))
  have b : ∑ i ∈ s ∩ range j, g i ≤ ∑ i ∈ range j, g i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i hi _ =>
      sub_nonneg.mpr (log_le_log (hu j) (mono (mem_range.mp hi).le))
  have z := a.trans b
  simp only [g, sum_sub_distrib, sum_const, hs, card_range, nsmul_eq_mul] at z
  exact (sub_le_sub_iff_right _).mp z

def coef (u : ℕ → ℝ) (n j : ℕ) :=
  ∑ s ∈ powersetCard j (range n), ∏ i ∈ s, u i

theorem bounds (hu : ∀ i, 0 < u i) (mono : Antitone u) (hj : j ≤ n) :
    (∏ i ∈ range j, u i) ≤ coef u n j ∧
      coef u n j ≤ (n.choose j : ℝ) * ∏ i ∈ range j, u i := by
  constructor
  · exact single_le_sum (f := fun s : Finset ℕ => ∏ i ∈ s, u i)
      (fun s _ => (prod_pos fun i _ => hu i).le)
      (mem_powersetCard.mpr ⟨range_mono hj,card_range j⟩)
  · unfold coef
    have upper := sum_le_sum (s := powersetCard j (range n))
      (fun s h => leading hu mono s (mem_powersetCard.mp h).2)
    simpa only [sum_const, card_powersetCard, card_range, nsmul_eq_mul] using upper

theorem log_error (hu : ∀ i, 0 < u i) (mono : Antitone u) (hj : j ≤ n)
    {V : ℝ} (eq : coef u n j = (n.choose j : ℝ)*V) :
    log V ≤ ∑ i ∈ range j, log (u i) ∧
      (∑ i ∈ range j, log (u i)) ≤ log V + (n:ℝ)*log 2 := by
  obtain ⟨a,b⟩ := bounds hu mono hj
  rw [eq] at a b
  have h : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have p : 0 < ∏ i ∈ range j, u i := prod_pos fun i _ => hu i
  have v : 0 < V := pos_of_mul_pos_right (p.trans_le a) h.le
  rw [← log_prod _ _ (fun i _ => (hu i).ne')]
  refine ⟨log_le_log v ((mul_le_mul_iff_right₀ h).mp b),?_⟩
  have l : (n.choose j : ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n j
  have m := log_le_log p (a.trans (mul_le_mul_of_nonneg_right l v.le))
  rw [log_mul (by positivity) v.ne',log_pow,add_comm] at m
  exact m

theorem equation6 {n j : ℕ → ℕ} {L : ℕ → ℕ → ℝ} {V : ℕ → ℝ} {y : ℝ}
    (hn : Tendsto n atTop atTop)
    (hu : ∀ i l, 0 < L i l) (mono : ∀ i, Antitone (L i))
    (hj : ∀ᶠ i in atTop, j i ≤ n i)
    (eq : ∀ᶠ i in atTop, coef (L i) (n i) (j i) = ((n i).choose (j i) : ℝ)*V i)
    (lim : Tendsto (fun i => log (V i)/(n i : ℝ)^2) atTop (𝓝 y)) :
    Tendsto (fun i => (∑ l ∈ range (j i), log (L i l))/(n i : ℝ)^2) atTop (𝓝 y) := by
  have h : Tendsto (fun i => log 2/(n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have z := lim.add h
  rw [add_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim z ?_ ?_
  · filter_upwards [hj,eq] with i hi he
    exact div_le_div_of_nonneg_right (log_error (hu i) (mono i) hi he).1 (sq_nonneg _)
  · filter_upwards [hj,eq,hn.eventually (eventually_gt_atTop 0)] with i hi he hn'
    have k := div_le_div_of_nonneg_right (log_error (hu i) (mono i) hi he).2
      (sq_nonneg (n i : ℝ))
    refine k.trans (le_of_eq ?_)
    have p : (n i : ℝ) ≠ 0 := by positivity
    field_simp

/-- A finite certificate for the negative logarithm of a partial product.
Only the error of the ratio of integrals remains as input. -/
theorem integral_error (hu : ∀ i, 0 < u i) (mono : Antitone u) (hj : j ≤ n)
    (hn : 0 < n) {V F E : ℝ} (eq : coef u n j = (n.choose j : ℝ)*V)
    (err : |log V/(n:ℝ)^2 + F| ≤ E) :
    |energy (fun l => -log (u l)/(n:ℝ)) n j - F| ≤ E + log 2/(n:ℝ) := by
  have a := log_error hu mono hj eq
  have e : energy (fun l => -log (u l)/(n:ℝ)) n j =
      -(∑ l ∈ range j, log (u l))/(n:ℝ)^2 := by
    unfold energy
    simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib, sq, mul_inv_rev]
    ring
  have h : 0 < (n:ℝ) := by positivity
  have b := div_le_div_of_nonneg_right a.2 (sq_nonneg (n:ℝ))
  have d := div_le_div_of_nonneg_right a.1 (sq_nonneg (n:ℝ))
  rw [add_div,show (n:ℝ)*log 2/(n:ℝ)^2 = log 2/(n:ℝ) by field_simp] at b
  rw [e,neg_div]
  have c : 0 ≤ log 2/(n:ℝ) := div_nonneg (log_nonneg (by norm_num)) h.le
  rcases abs_le.mp err with ⟨l,r⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms integral_error
#print axioms leading
#print axioms bounds
#print axioms log_error
#print axioms equation6
end
end Passive.Quantile
