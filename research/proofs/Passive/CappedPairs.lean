import Passive.EnergyLimit

namespace Passive.Charge
noncomputable section
open Finset Filter Topology Real Quantile
variable {n : ℕ}

theorem cap_symm (m : ℕ) (z w : ℂ) : cap m z w = cap m w z := by
  simp only [cap,norm_sub_rev z w]

def score (m : ℕ) (z : Fin n → ℂ) :=
  ∑ i, ∑ j ∈ Ioi i, 2 * cap m (z j) (z i)

theorem twice (f : Fin n → Fin n → ℝ) (sym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j ∈ Ioi i, 2*f j i) = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  let g (i j : Fin n) := if i < j then f j i else 0
  have eq (i j : Fin n) : f i j = g i j + g j i + (if j = i then f i i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h,not_lt.mpr h.le,h.ne',sym i j]
    · subst j
      simp [g]
    · simp [g,h,not_lt.mpr h.le,h.ne]
  have upper (i : Fin n) : (∑ j, g i j) = ∑ j ∈ Ioi i, f j i := by
    have hi : Ioi i = univ.filter (i < ·) := by ext; simp
    rw [hi,sum_filter]
  have e : (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, (g i j + g j i + (if j = i then f i i else 0)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => eq i j
  rw [e]
  have swap : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := sum_comm
  simp only [sum_add_distrib,swap,upper,sum_ite_eq',mem_univ,if_true,← mul_sum]
  ring

theorem full_score (m : ℕ) (z : Fin n → ℂ) :
    ∑ i, ∑ j, cap m (z i) (z j) = score m z + n*(m:ℝ) := by
  unfold score
  rw [twice (fun i j => cap m (z i) (z j)) (fun i j => cap_symm m (z i) (z j))]
  simp

theorem exp_score (m : ℕ) (z : Fin n → ℂ) :
    exp (-score m z) = ∏ i, ∏ j ∈ Ioi i, (max (exp (-(m:ℝ))) ‖z j-z i‖)^2 := by
  unfold score
  simp only [← sum_neg_distrib,exp_sum]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rw [cap,mul_neg,neg_neg,two_mul,exp_add,exp_log ((exp_pos _).trans_le (le_max_left ..)),sq]

theorem score_le {z : Fin n → ℂ} (hp : 0 < pairs z) (m : ℕ) :
    score m z ≤ -log (pairs z) := by
  rw [le_neg,← exp_le_exp,exp_log hp,exp_score]
  exact prod_le_prod (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _)
    (fun _ _ => prod_le_prod (fun _ _ => sq_nonneg _)
      (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _))

theorem score_limit (z : Fin n → ℂ) :
    Tendsto (fun m => exp (-score m z)) atTop (𝓝 (pairs z)) := by
  have e : Tendsto (fun m : ℕ => exp (-(m:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simp_rw [exp_score]
  apply tendsto_finset_prod
  intro i _
  apply tendsto_finset_prod
  intro j _
  have h := e.max (tendsto_const_nhds (x := ‖z j-z i‖))
  rw [max_eq_right (norm_nonneg _)] at h
  exact h.pow 2

theorem score_cont {X : Type} [TopologicalSpace X] {z : X → Fin n → ℂ}
    (hz : Continuous z) (m : ℕ) : Continuous fun t => score m (z t) := by
  unfold score
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  unfold cap
  apply continuous_const.mul
  exact (Continuous.log (by fun_prop) (fun _ =>
    ne_of_gt ((exp_pos _).trans_le (le_max_left ..)))).neg

theorem recover {X : Type} [TopologicalSpace X] [CompactSpace X]
    {z : X → Fin n → ℂ} (hz : Continuous z) {B : ℝ}
    (h : ∀ m, ∃ p, score m (z p) ≤ B) : ∃ p, exp (-B) ≤ pairs (z p) := by
  let s := fun m => {p | score m (z p) ≤ B}
  have cl (m) : IsClosed (s m) := isClosed_le (score_cont hz m) continuous_const
  have step (m : ℕ) : s (m+1) ⊆ s m := by
    intro p hp
    refine le_trans ?_ (show score (m+1) (z p) ≤ B from hp)
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (cap_mono _ _ (Nat.le_succ m)) (by norm_num)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s step h
    (cl 0).isCompact cl
  refine ⟨p,ge_of_tendsto (score_limit _) (Eventually.of_forall fun m => ?_)⟩
  exact exp_le_exp.mpr (neg_le_neg (Set.mem_iInter.mp hp m))

#print axioms full_score
#print axioms score_le
#print axioms recover
end
end Passive.Charge
