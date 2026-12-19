import Passive.OvalCaps

namespace Passive.Ellipse.Segment
noncomputable section
open Charge MeasureTheory
variable {e t B : ℝ} (I : Segment e) (μ : Measure I.X) [IsProbabilityMeasure μ]
  (ν : Measure Angle) [IsProbabilityMeasure ν]

def slice (t : ℝ) (j : ℕ) :=
  t^2*(-(I.M μ j*I.M μ j)/j/(1+e^j)) -
    (2*t*(1-t))*(I.M μ j*cosMean ν j/j)

def defect (t : ℝ) (j : ℕ) :=
  (((1-t)*(1+e^j)*cosMean ν j+t*I.M μ j)^2/(1+e^j) +
    (1-t)^2*(1-e^j)*(sinMean ν j)^2)/j

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem square_identity (t : ℝ) (j : ℕ) :
    (1-t)^2*modeCost e ν j - I.slice μ ν t j = I.defect μ ν t j := by
  have p := I.low.lo
  have m : 0 < 1+e^j := by positivity
  rcases j.eq_zero_or_pos with h|h
  · simp [h,modeCost,slice,defect]
  have d : 0 < (j:ℝ) := by exact_mod_cast h
  unfold modeCost slice defect
  field_simp
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem defect_pos (t : ℝ) (j : ℕ) : 0 ≤ I.defect μ ν t j := by
  have p := I.low.lo
  have m := sub_nonneg.mpr (pow_le_one₀ p I.low.unit (n := j))
  unfold defect
  positivity

theorem slices (t : ℝ) : HasSum (I.slice μ ν t)
    (t^2*I.correction μ - (2*t*(1-t))*I.coupling μ ν) :=
  ((I.regular_mean μ).mul_left (t^2)).sub ((I.coupled_mean μ ν).mul_left (2*t*(1-t)))

theorem energy_floor (t : ℝ) (h : ∀ n, exterior e ν n ≤ B) :
    t^2*I.correction μ ≤ 2*t*(1-t)*I.coupling μ ν+(1-t)^2*B := by
  obtain ⟨W,l,s⟩ := (cap_series ν I.low.lo I.low.unit).mp h
  have k := hasSum_le (fun j => sub_nonneg.mp ((I.square_identity μ ν t j).symm ▸
    I.defect_pos μ ν t j : 0 ≤ (1-t)^2*modeCost e ν j-I.slice μ ν t j))
    (I.slices μ ν t) (s.mul_left ((1-t)^2))
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (1-t))]

theorem energy_match (l : 0 ≤ t) (u : t ≤ 1/2) :
    ∃ B : ℝ, (∀ n, exterior e (I.balance μ l u).law n ≤ B) ∧
      t^2*I.correction μ = 2*t*(1-t)*I.coupling μ (I.balance μ l u).law+(1-t)^2*B := by
  let v := (I.balance μ l u).law
  have m : 0 < 1-t := by linarith
  have p := (pow_pos m 2).ne'
  have j : (fun j => I.slice μ v t j/((1-t)^2)) = modeCost e v := by
    funext j
    rw [div_eq_iff p,mul_comm]
    apply sub_eq_zero.mp
    rw [← neg_eq_zero,neg_sub,I.square_identity]
    cases j with
    | zero => simp [defect]
    | succ k =>
      obtain ⟨a,b⟩ := I.cancelled μ l u k
      unfold v defect
      rw [a,b]
      simp
  have s := (I.slices μ v t).div_const ((1-t)^2)
  rw [j] at s
  refine ⟨_,(cap_series v I.low.lo I.low.unit).mpr ⟨_,le_rfl,s⟩,?_⟩
  rw [mul_div_cancel₀ _ p]
  unfold v
  ring

#print axioms square_identity
#print axioms energy_floor
#print axioms energy_match
end
end Passive.Ellipse.Segment
