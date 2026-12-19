import Passive.DiskAbel
import Passive.DiskPeak
namespace Passive.Ellipse.Segment
noncomputable section
open MeasureTheory Charge
variable (I : Segment 0) (μ : Measure I.X) [IsProbabilityMeasure μ]
  (ν : Measure Angle) [IsProbabilityMeasure ν] {t : ℝ}

theorem sharp_floor (l : 0 ≤ t) (u : t < 1) {B : ℝ} (b : ∀ n, exterior 0 ν n ≤ B)
    (h : 2*t*(1-t)*I.coupling μ ν+(1-t)^2*B ≤ t^2*I.correction μ) :
    t*I.rim.peak μ ≤ 1 := by
  obtain ⟨W,k,s⟩ := (cap_series ν le_rfl zero_le_one).mp b
  have d := (s.mul_left ((1-t)^2)).sub (I.slices μ ν t)
  simp_rw [I.square_identity] at d
  have z (j : ℕ) : I.defect μ ν t j ≤ 0 := by
    have g := d.summable.sum_le_tsum {j} (fun i _ => I.defect_pos μ ν t i)
    rw [Finset.sum_singleton,d.tsum_eq] at g
    linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (1-t))]
  have m := sub_pos.mpr u
  have e (j : ℕ) : -cosMean ν (j+1) = t/(1-t)*I.M μ (j+1) := by
    have g := z (j+1)
    simp only [defect,zero_pow (Nat.succ_ne_zero j),add_zero,sub_zero,div_one,mul_one] at g
    rw [div_nonpos_iff] at g
    have a : (0:ℝ) < ↑(j+1:ℕ) := by positivity
    have y : (1-t)*cosMean ν (j+1)+t*I.M μ (j+1) = 0 := by
      rcases g with ⟨b,c⟩|⟨b,c⟩
      · exfalso; linarith
      · exact sq_eq_zero_iff.mp (le_antisymm (by
          linarith [mul_nonneg (sq_nonneg (1-t)) (sq_nonneg (sinMean ν (j+1)))]) (sq_nonneg _))
    rw [div_mul_eq_mul_div,eq_div_iff m.ne']
    linarith
  have g : HasSum (fun j => -cosMean ν (j+1)) (t/(1-t)*((I.rim.peak μ-1)/2)) := by
    simp_rw [e]
    apply HasSum.mul_left
    convert (I.peak_sum μ).div_const 2 using 1
    funext j; ring
  have p := cosine_obstruction ν g (fun j => by
    rw [e]; exact mul_nonneg (div_nonneg l m.le) (I.M_pos μ j))
  rw [div_mul_eq_mul_div,div_le_iff₀ m] at p
  linarith

theorem sharp_match (u : t < 1)
    (g : ∀ j, (1-t)*cosMean ν (j+1)+t*I.M μ (j+1) = 0 ∧ sinMean ν (j+1) = 0) :
    ∃ B : ℝ, (∀ n, exterior 0 ν n ≤ B) ∧
      t^2*I.correction μ = 2*t*(1-t)*I.coupling μ ν+(1-t)^2*B := by
  have p := (pow_pos (sub_pos.mpr u) 2).ne'
  have j : (fun j => I.slice μ ν t j/((1-t)^2)) = modeCost 0 ν := by
    funext j
    rw [div_eq_iff p,mul_comm]
    apply sub_eq_zero.mp
    rw [← neg_eq_zero,neg_sub,I.square_identity]
    cases j with
    | zero => simp [defect]
    | succ k => simp [defect,(g k).1,(g k).2]
  have s := (I.slices μ ν t).div_const ((1-t)^2)
  rw [j] at s
  refine ⟨_,(cap_series ν le_rfl zero_le_one).mpr ⟨_,le_rfl,s⟩,?_⟩
  rw [mul_div_cancel₀ _ p]
  ring

#print axioms sharp_floor
#print axioms sharp_match
end
end Passive.Ellipse.Segment
