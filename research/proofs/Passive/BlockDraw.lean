import Passive.Draw

namespace Passive.Charge
noncomputable section
open MeasureTheory Finset Quantile Real
variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem block_sum {A B : Type} (S : Finset (Fin n)) (a b : A) (c d : B) (f : A → B → ℝ) :
    (∑ i, f (chooseBlock S a b i) (chooseBlock S c d i)) =
    S.card * f a c + Sᶜ.card * f b d := by
  rw [← sum_add_sum_compl S]
  congr 1
  · exact (sum_congr rfl (fun i hi => show f (chooseBlock S a b i) (chooseBlock S c d i) =
        f a c by simp [chooseBlock,hi])).trans (by simp)
  · exact (sum_congr rfl (fun i hi => show f (chooseBlock S a b i) (chooseBlock S c d i) =
        f b d by simp [chooseBlock,mem_compl.mp hi])).trans (by simp)

def total (j k : ℕ) (u v w : ℝ) :=
  (j:ℝ)*(j-1:ℝ)*u + 2*j*k*v + (k:ℝ)*(k-1:ℝ)*w

theorem total_le (j k : ℕ) {u v w U V W : ℝ} (a : u ≤ U) (b : v ≤ V) (c : w ≤ W) :
    total j k u v w ≤ total j k U V W := by
  have h (l : ℕ) : 0 ≤ (l:ℝ)*(l-1:ℝ) := by
    by_cases hl : l = 0
    · simp [hl]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (h j))
    (mul_le_mul_of_nonneg_left b (by positivity))) (mul_le_mul_of_nonneg_left c (h k))

theorem normalized (hn : 0 < n) (S : Finset (Fin n)) (u v w : ℝ) :
    total S.card Sᶜ.card u v w / (n:ℝ)^2 =
      mix (mass n S.card) u v w - (mass n S.card*u+(1-mass n S.card)*w)/n := by
  unfold total mix mass
  rw [card_compl,Fintype.card_fin,Nat.cast_sub (card_finset_fin_le S)]
  have ne : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable (x y : C(X, ℂ))

theorem block_draw (S : Finset (Fin n)) (m : ℕ) (p : Laws X) :
    ∃ t, score m (sample x y S t) ≤ total S.card Sᶜ.card
      (part x x m (p.1,p.1)) (part x y m p) (part y y m (p.2,p.2)) := by
  let μ := chooseBlock S p.1 p.2
  let z := chooseBlock S x y
  obtain ⟨t,h⟩ := draw μ z m
  refine ⟨t,h.trans (le_of_eq ?_)⟩
  have row (i) : (∑ j, part (z i) (z j) m (μ i,μ j)) =
      S.card * part (z i) x m (μ i,p.1) + Sᶜ.card * part (z i) y m (μ i,p.2) :=
    block_sum S x y p.1 p.2 (fun a b => part (z i) a m (μ i,b))
  simp_rw [row]
  rw [block_sum S x y p.1 p.2 (fun a b =>
    S.card * part a x m (b,p.1) + Sᶜ.card * part a y m (b,p.2)),
    block_sum S x y p.1 p.2 (fun a b => part a a m (b,b)),part_rev x y]
  unfold total
  ring

theorem trial (hn : 0 < n) (S : Finset (Fin n)) {P : ℝ}
    (ub : ∀ t, pairs (sample x y S t) ≤ P) :
    trialBound x y (mass n S.card) n (-(log P/(n:ℝ)^2)) := by
  intro p u v w g
  have cont : Continuous (sample x y S) :=
    continuous_pi fun i => (chooseBlock S x y i).continuous.comp (continuous_apply i)
  obtain ⟨t,h⟩ := recover cont (B := total S.card Sᶜ.card u v w) (fun m => by
    obtain ⟨t,ht⟩ := block_draw x y S m p
    exact ⟨t,ht.trans (total_le _ _ (g m).1 (g m).2.1 (g m).2.2)⟩)
  have l := log_le_log (exp_pos _) (h.trans (ub t))
  rw [log_exp] at l
  rw [← normalized hn S u v w,← neg_div]
  exact div_le_div_of_nonneg_right (neg_le.mp l) (sq_nonneg _)

#print axioms trial
end
end Passive.Charge
