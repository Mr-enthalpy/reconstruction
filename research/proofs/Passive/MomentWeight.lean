import Passive.CrossError
import Passive.Crop

namespace Passive.Aperture
noncomputable section
open Finset Filter

private def running (k : ℤ) := 2*primitive k + 2 - if 0 < k then 1 else 0

private theorem running_step (k : ℤ) : weight k ≤ running (k+1)-running k := by
  rcases lt_trichotomy k 0 with l|rfl|r
  · simp only [running,if_neg (show ¬0 < k+1 by omega),if_neg l.not_gt]
    linarith [step k]
  · norm_num [running,weight,primitive]
  · simp only [running,if_pos (show 0 < k+1 by omega),if_pos r]
    linarith [step k]

private theorem running_limits (k : ℤ) : 0 ≤ running k ∧ running k ≤ 5 := by
  unfold running
  split
  · have a : 0 < (k:ℝ) := by exact_mod_cast ‹0 < k›
    have b : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [primitive,if_pos ‹0 < k›]
    constructor <;> linarith [one_div_le_one_div_of_le zero_lt_one b,one_div_pos.mpr a]
  · have a : (k:ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    rw [primitive,if_neg ‹¬0 < k›]
    constructor <;> linarith [one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ 1-k by linarith),
      one_div_pos.mpr (show (0:ℝ) < 1-k by linarith)]

theorem weight_finite (S : Finset ℤ) : ∑ k ∈ S, weight k ≤ 5 := by
  have mono : Monotone running := monotone_int_of_le_succ fun n =>
    sub_nonneg.mp ((weight_pos n).le.trans (running_step n))
  have b : ∀ k : ℤ, (∀ j ∈ S, j < k) → ∑ j ∈ S, weight j ≤ running k := by
    induction S using Finset.induction_on_max with
    | h0 => intro k _; rw [sum_empty]; exact (running_limits k).1
    | step a S h ih =>
      intro k p
      have m := mono (show a+1 ≤ k by have := p a (mem_insert_self a S); omega)
      rw [sum_insert (show a ∉ S from fun t => (lt_irrefl a) (h a t))]
      linarith [ih a h,running_step a]
  obtain ⟨k,hk⟩ := S.bddAbove
  exact (b (k+1) fun j hj => lt_of_le_of_lt (hk hj) (by omega)).trans (running_limits _).2

theorem pair_finite {ι : Type} (S : Finset ι) (f : ι → ℤ) (hf : Function.Injective f) :
    ∑ i ∈ S, pairWeight (f i) ≤ 10 := by
  have b (z : ℤ) : ∑ i ∈ S, weight (f i+z) ≤ 5 := by
    have j : Function.Injective (fun i => f i+z) := fun _ _ h => hf (add_right_cancel h)
    rw [← sum_image j.injOn]
    exact weight_finite _
  simp only [pairWeight,sum_add_distrib,sub_eq_add_neg]
  linarith [b (-1),b 1]

theorem pair_control {g : ℤ → ℝ} {c : ℝ} (p : 0 ≤ c) (a : ∀ j, |g j| ≤ c*pairWeight j) :
    Summable (fun i => |g i|) ∧ (∑' i, |g i|) ≤ c*10 ∧ Budget g (c*10) := by
  have b {ι : Type} (S : Finset ι) (f : ι → ℤ) (hf : Function.Injective f) :
      ∑ i ∈ S, |g (f i)| ≤ c*10 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pair_finite S f hf) p)
    rw [mul_sum]
    exact sum_le_sum fun i _ => a _
  have f (S : Finset ℤ) : ∑ i ∈ S, |g i| ≤ c*10 := b S id Function.injective_id
  have j := summable_of_sum_le (fun i => abs_nonneg (g i)) f
  refine ⟨j,le_of_tendsto j.hasSum (Eventually.of_forall f),by positivity,fun k n => ⟨?_,?_⟩⟩
  · exact b univ (fun i : Fin n => k+i.val) (by intro i j e; dsimp at e; omega)
  · exact b univ (fun i : Fin n => k-i.val) (by intro i j e; dsimp at e; omega)

#print axioms pair_control
end
end Passive.Aperture
