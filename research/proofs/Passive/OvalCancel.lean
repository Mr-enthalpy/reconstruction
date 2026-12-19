import Passive.OvalMeans

namespace Passive.Ellipse.Segment
noncomputable section
open MeasureTheory Charge
variable {e : ℝ} (I : Segment e) (μ : Measure I.X) [IsProbabilityMeasure μ]
  {t : ℝ}

def balance (l : 0 ≤ t) (u : t ≤ 1/2) : Spectrum where
  val j := -(t/(1-t)) * (I.M μ (j+1)/(1+e^(j+1)))
  bd j := by
    have m : 0 < 1-t := by linarith
    let f := fun x : I.X => P e x.val (j+1)/(1+e^(j+1))
    have c : Continuous f := by
      have d := continuous_P e (j+1)
      unfold f
      fun_prop
    have b := mean_abs (μ := μ) c (b := envelope j)
      (fun x => (source (I.range x.property)).bd j)
    unfold f at b
    rw [integral_div] at b
    rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg l m.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (show t/(1-t) ≤ 1 from (div_le_one m).mpr (by linarith))).trans b

theorem cancelled (l : 0 ≤ t) (u : t ≤ 1/2) (j : ℕ) :
    let ν := (I.balance μ l u).law
    (1-t)*(1+e^(j+1))*cosMean ν (j+1)+t*I.M μ (j+1) = 0 ∧
    sinMean ν (j+1) = 0 := by
  obtain ⟨a,b⟩ := (I.balance μ l u).moments j
  refine ⟨?_,b⟩
  dsimp only [cosMean]
  rw [a]
  have h := I.low.lo
  have v : 0 < 1-t := by linarith
  have n : 0 < 1+e^(j+1) := by positivity
  simp only [balance]
  field_simp
  ring

#print axioms cancelled
end
end Passive.Ellipse.Segment
