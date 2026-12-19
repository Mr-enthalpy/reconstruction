import Passive.CayleyRecur

namespace Passive.Ellipse.Rim
noncomputable section
open Real
variable (I : Rim)

theorem peak_error :
    |I.invariantPeak - π/2| ≤ 2*π*I.R := by
  have a := I.pos
  have b := I.half
  obtain ⟨p,q⟩ := Period.comp_bounds a (by linarith)
  obtain ⟨l,h⟩ := Period.P_bounds p q.le
  have g : 1 ≤ I.normal.peakVal ∧ I.normal.peakVal ≤ cayley I.R :=
    I.normal.peak_range I.normal.chosen
  have j : 1-2*I.R ≤ Period.comp I.R := by
    rw [Period.comp,le_div_iff₀ (by positivity : 0 < 1+I.R)]
    nlinarith
  have c : cayley I.R ≤ 1+4*I.R := by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-I.R)]
    nlinarith
  have z : 0 < I.normal.peakVal := by linarith
  have u : I.invariantPeak ≤ I.normal.peakVal*(π/2) := by
    apply (mul_le_mul_of_nonneg_left h (mul_pos z p).le).trans
    field_simp
    exact le_rfl
  have d : Period.comp I.R*(π/2) ≤ I.invariantPeak :=
    mul_le_mul (le_mul_of_one_le_left p.le g.1) l (by positivity) (mul_pos z p).le
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right (g.2.trans c) pi_pos.le,
    mul_le_mul_of_nonneg_right j pi_pos.le,mul_pos pi_pos a]

theorem invariant_value (q : I.R ≤ 1/3) : I.invariantPeak = π/2 := by
  have h (n : ℕ) (M : Rim) (a : M.R ≤ 1/3) :
      2^n * |M.invariantPeak-π/2| ≤ 2*π*M.R := by
    induction n generalizing M with
    | zero => simpa using M.peak_error
    | succ n ih =>
      have u := ih M.folded (by linarith [M.half_step])
      rw [M.peak_recur a] at u
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left M.half_step pi_pos.le]
  by_contra j
  have p := abs_pos.mpr (sub_ne_zero.mpr j)
  obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (2*π*I.R/ |I.invariantPeak-π/2|)
    (by norm_num : (1:ℝ) < 2)
  exact (h n I q).not_gt ((div_lt_iff₀ p).mp g)

#print axioms invariant_value
end
end Passive.Ellipse.Rim
