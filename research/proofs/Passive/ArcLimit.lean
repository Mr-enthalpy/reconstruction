import Passive.ArcShift
import Passive.Interior

/-! The interior root law in the actual one-shift experiment, with the
coefficient identity and the two energy inputs displayed explicitly. -/
namespace Passive.Arc
noncomputable section
open Filter Real Sensor Leak Quantile Rates
open scoped Topology

theorem ratio_bound {k n : ℕ → ℕ} {α : ℝ}
    (hp : ∀ i, 0 < k i) (ha : 0 < α)
    (h : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 α)) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, √(2*(n i:ℝ)-1) ≤ u*k i := by
  have g : Tendsto (fun i => (n i:ℝ)/k i) atTop (𝓝 (α⁻¹)) := by
    simpa only [mass,inv_div] using h.inv₀ ha.ne'
  obtain ⟨u,hu⟩ := (Metric.isBounded_range_of_tendsto _ g).bddAbove
  refine ⟨max 1 u,zero_lt_one.trans_le (le_max_left ..),fun i => ?_⟩
  have p : (0:ℝ) < k i := by exact_mod_cast hp i
  have z : (n i:ℝ)/k i ≤ u := hu (Set.mem_range_self i)
  apply le_trans _ ((div_le_iff₀ p).mp (z.trans (le_max_right 1 _)))
  exact sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith [sq_nonneg ((n i:ℝ)-1)]⟩

theorem shift_limit {d k : ℕ → ℕ} {a b α B D r : ℝ}
    {ε : ℕ → ℝ} {F : ℝ → ℝ} {V : ℕ → ℕ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ha : 0 < α) (hb : α < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α))
    (eight : ∀ i j, j ≤ d i+2 →
      (generating (row (d i) ab 0) (d i+2)).coeff j = ((d i+2).choose j : ℝ)*V i j)
    (asym : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => log (V i (j i))/((d i+2:ℕ):ℝ)^2) atTop (𝓝 (-F t)))
    (hc : 0 ≤ B) (trial : ∀ t : ℝ, 0 < t → t < 1 →
      F t ≤ F α + D*(t-α) + B*(t-α)^2)
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    HasDerivAt F D α ∧
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(D/(2*α)))) r)) := by
  choose N reg using fun i => prepared (d i) lo ab hi
  have hn : Tendsto (fun i => d i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => (hd i).le) hk
  obtain ⟨u,hu,ub⟩ := ratio_bound (n := fun i => d i+2) hp ha ratio
  apply interior (d := fun i => d i+1) (n := fun i => d i+2)
    (L := fun i => row (d i) ab 0) (l := 1/2) hn hk hp ha hb ratio
    (fun i => row_pos _ _ _) (fun i => sorted _ _ _) eight asym hc trial
    (by norm_num) hu _ ab (by linarith) reg he er
  intro i
  have q := shift_width lo ab hi (reg i) (hd i)
  constructor
  · linarith [q.1]
  · rw [← mul_assoc]
    exact q.2.trans (mul_le_mul_of_nonneg_right (ub i) (sqrt_nonneg _))

#print axioms ratio_bound
#print axioms shift_limit
end
end Passive.Arc
