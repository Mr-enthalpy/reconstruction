import Passive.PhaseSymbol

/-! Folding the Laurent coefficient at j to the analytic monomial of degree |j-1|. -/
namespace Passive.Aperture
noncomputable section
open Real Finset Filter Topology Coherent

def liftPoly (S : Finset ℤ) (z : ℂ) := ∑ j ∈ S, (profile j:ℂ)*z^(j-1).natAbs

theorem circle_fold {w : ℂ} (hw : ‖w‖ = 1) (j : ℤ) :
    ((profile j:ℂ)*w^(j-1).natAbs).re = (wave profile w j / w).re := by
  have p : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  rw [wave,mul_div_assoc,(show w^j / w = w^(j-1) by
    rw [zpow_sub₀ p,zpow_one]),Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 (j-1) with a|a
  · rw [abs_of_nonneg a]
  · rw [abs_of_nonpos a,zpow_neg,Complex.inv_re,Complex.normSq_eq_norm_sq,norm_zpow,hw,
      one_zpow,one_pow,div_one]

theorem lift_endpoint {x : ℝ} (hx : x ≠ 0) (hs : |x| < 1) :
    Tendsto (fun S => (liftPoly S x).re) atTop (𝓝 (seriesJ x)) := by
  let f (j : ℤ) := profile j*x^(j-1).natAbs
  have a : Summable f := by
    apply Summable.of_norm_bounded profile_mass.1
    intro i
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hs.le)
  let g (j : ℤ) := f (j+1)
  have u : Summable (fun n : ℕ => g (n+1)) :=
    a.comp_injective (i := fun n : ℕ => (n:ℤ)+1+1) (by intro i j e;dsimp at e;omega)
  have v : Summable (fun n : ℕ => g (-(n+1))) :=
    a.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)+1) (by intro i j e;dsimp at e;omega)
  have e : ∑' j, f j = seriesJ x := by
    rw [← (Equiv.addRight (1:ℤ)).tsum_eq f]
    change ∑' j, g j = _
    rw [tsum_of_add_one_of_neg_add_one u v,add_right_comm,← u.tsum_add v]
    have k : g 0 = kernel 1 := by simp [g,f,profile_kernel]
    rw [k,← eq_sub_iff_add_eq]
    refine (HasSum.tsum_eq ((sum_j hx hs).congr_fun ?_))
    intro n
    simp only [g,f,profile_kernel,add_sub_cancel_right]
    rw [show (-(↑n+1:ℤ)+1) = -↑n by omega,Int.natAbs_neg,Int.natAbs_neg,
      show ((↑n:ℤ)+1+1).natAbs = n+2 by omega,
      show ((↑n:ℤ)+1).natAbs = n+1 by omega,Int.natAbs_natCast]
    ring
  rw [← e]
  simpa only [liftPoly,Complex.re_sum,Complex.re_ofReal_mul,← Complex.ofReal_pow,
    Complex.ofReal_re,f] using a.hasSum

theorem chi_pos {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/4) : 0 < -seriesJ (-b) := by
  have k := (abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -b) (by rw [abs_neg,abs_of_pos hb];linarith) 3)).2
  norm_num [sum_range_succ,abs_of_pos hb] at k
  have l : b^4/(1-b) ≤ b^2/12 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-b)]
    nlinarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 1/16 by nlinarith) (sq_nonneg b),
      mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
  have z : log (1+b) ≤ b-b^2/3 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
  have v : 0 < response b := by
    rw [response,if_neg hb.ne',sub_pos]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg b),
      mul_le_mul_of_nonneg_left hu (sq_nonneg b),sq_nonneg (b^2)]
  rw [← centered hb hu] at v
  have up : 0 < b/(1-b^2) := div_pos hb (by nlinarith)
  exact pos_of_mul_pos_right (by linarith : 0 < b/(1-b^2)* -seriesJ (-b)) up.le

#print axioms circle_fold
#print axioms lift_endpoint
#print axioms chi_pos
end
end Passive.Aperture
