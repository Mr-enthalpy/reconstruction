import Passive.LandenEnergy
import Passive.LandenLog
import Passive.GaussRatio

namespace Passive.Ellipse.Rim
noncomputable section
open Real Period
variable (I : Rim)

theorem ratio_double : Period.ratio I.folded.R = 2*Period.ratio I.R := by
  have p := I.spos
  have a := I.pos
  have b : I.R < 1 := by linarith [I.half]
  have g : cross I.folded.R = I.R := by
    rw [cross,folded_R,sqrt_sq p.le,div_eq_iff (by positivity)]
    exact I.center_eq.symm
  have h : Period.comp I.folded.R = √(1-I.R^2) := by
    have c := (comp_bounds I.folded.pos (by linarith [I.folded.half])).1
    have d := dual I.folded.pos
    rw [g] at d
    rw [show 1-I.R^2 = Period.comp I.folded.R ^ 2 by linarith,sqrt_sq c.le]
  rw [Period.ratio,g,h,quad a,Period.ratio,complement a b]
  have m : 0 < 1+I.R := by positivity
  have l : 0 < √(1-I.R^2) := sqrt_pos.mpr (by nlinarith)
  have u := (P_bounds l (sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩)).1
  have v : 0 < Period.P 1 (√(1-I.R^2)) := by linarith [pi_pos]
  field_simp

theorem ratio_eq : I.V = Period.ratio I.R := by
  apply I.rigidity (W := fun M => Period.ratio M.R) ratio_double
    (C := reference.V + 3*log 2 + 4 + 2*π + |reference.V|)
  intro M
  have h := ratio_log M.pos (by linarith [M.half])
  have u := M.energy_ceiling
  have l := M.energy_floor
  rw [abs_le]
  constructor <;> linarith [neg_le_abs reference.V,abs_nonneg reference.V,
    log_nonneg (by norm_num : (1:ℝ) ≤ 2),pi_pos]

#print axioms ratio_double
#print axioms ratio_eq
end
end Passive.Ellipse.Rim
