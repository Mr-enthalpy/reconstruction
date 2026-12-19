import Passive.LandenEven
import Passive.LandenLift
import Passive.LandenProduct

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem double_energy : I.folded.V = 2 * I.V := by
  rw [← I.invariant]
  apply le_antisymm
  · obtain ⟨μ,i,h,e⟩ := I.even_law
    apply lower
    exact ⟨μ.map I.fold,Measure.isProbabilityMeasure_map I.fold_cont.measurable.aemeasurable,
      fun n => (I.fold_cost h n).1.trans (mul_le_mul_of_nonneg_left (e n) (by norm_num))⟩
  obtain ⟨ν,j,g⟩ := I.folded.equilibrium
  obtain ⟨μ,i,h,rfl⟩ := I.lift_law ν
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply lower
  exact ⟨μ,i,fun n => (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    ((I.fold_cost h n).2.trans (g _))⟩

theorem folded_R : I.folded.R = I.s^2 := by simp [R,folded,radius]

theorem rigidity {W : Rim → ℝ} (h : ∀ M, W M.folded = 2*W M)
    {C : ℝ} (b : ∀ M : Rim, |M.V-W M| ≤ C) : I.V = W I := by
  have aux (n : ℕ) (M : Rim) : 2^n * |M.V-W M| ≤ C := by
    induction n generalizing M with
    | zero => simpa using b M
    | succ n ih =>
      have u := ih M.folded
      rw [double_energy,h,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
        ← mul_assoc,← pow_succ] at u
      exact u
  by_contra l
  have p := abs_pos.mpr (sub_ne_zero.mpr l)
  obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (C/ |I.V-W I|) (by norm_num : (1:ℝ) < 2)
  exact (aux n I).not_gt ((div_lt_iff₀ p).mp g)

#print axioms double_energy
#print axioms rigidity
end
end Passive.Ellipse.Rim
