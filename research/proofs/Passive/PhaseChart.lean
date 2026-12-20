import Passive.PhaseMaximum
import Mathlib.Analysis.Complex.Schwarz

namespace Passive.Aperture
noncomputable section
open Set Real Metric

structure DiskChart where
  U : Set ℂ
  ho : IsOpen U
  hb : Bornology.IsBounded U
  zero : 0 ∈ U
  ψ : ℂ → ℂ
  φ : ℂ → ℂ
  dp : DifferentiableOn ℂ ψ U
  di : DifferentiableOn ℂ φ (ball 0 1)
  image : MapsTo ψ U (ball 0 1)
  back : MapsTo φ (ball 0 1) U
  origin : ψ 0 = 0
  left : LeftInvOn φ ψ U

namespace DiskChart
variable (D : DiskChart) {x : ℂ}

theorem inverse_zero : D.φ 0 = 0 := by simpa [D.origin] using D.left D.zero

theorem positive (hx : x ∈ D.U) (hn : x ≠ 0) : 0 < ‖D.ψ x‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hn ((D.left hx).symm.trans (by rw [h,D.inverse_zero]))

theorem schwarz (hx : x ∈ D.U) {f : ℂ → ℂ} (hd : Differentiable ℂ f) (h0 : f 0 = 0)
    {C : ℝ} (edge : ∀ z ∈ frontier D.U, ‖f z‖ ≤ C) :
    ‖f x‖ ≤ ‖D.ψ x‖*C := by
  by_cases n : x = 0
  · simp [n,D.origin,h0]
  rw [mul_comm,← div_le_iff₀ (D.positive hx n)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have eq : (f ∘ D.φ) 0 = 0 := by simp [D.inverse_zero,h0]
  have m : MapsTo (f ∘ D.φ) (ball 0 1) (ball ((f ∘ D.φ) 0) c) := by
    intro z hz
    rw [eq,mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le D.hb
      hd.diffContOnCl edge (subset_closure (D.back hz))) hc
  have a := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hd.differentiableOn.comp D.di D.back) m (D.image hx)
  rw [eq,Function.comp_apply,D.left hx,dist_zero_right,dist_zero_right,div_one] at a
  exact (div_le_iff₀ (D.positive hx n)).mpr a

theorem transfer (hx : x ∈ D.U) (hn : x ≠ 0)
    {P : ℂ → ℂ} (hd : Differentiable ℂ P) {e : ℝ}
    (edge : ∀ z ∈ frontier D.U, |log ‖z‖-(P z).re| ≤ e) :
    |log (‖D.ψ x‖/‖x‖)+(P x).re| ≤ e := by
  have n (z : ℂ) (hz : z ∈ frontier D.U) : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro v
    apply hz.2
    rw [D.ho.interior_eq,v]
    exact D.zero
  have p := norm_pos_iff.mpr hn
  have q := D.positive hx hn
  rw [abs_le,log_div q.ne' p.ne']
  constructor
  · let f (z : ℂ) := z * Complex.exp (-P z)
    have d : Differentiable ℂ f := differentiable_id.mul hd.neg.cexp
    have a : ‖f x‖ ≤ ‖D.ψ x‖*exp e := by
      refine D.schwarz hx d (by simp [f]) ?_
      intro z hz
      unfold f
      rw [norm_mul,Complex.norm_exp,Complex.neg_re,
        ← log_le_iff_le_exp (mul_pos (n z hz) (exp_pos _)),
        log_mul (n z hz).ne' (exp_pos _).ne',log_exp]
      linarith [(abs_le.mp (edge z hz)).2]
    unfold f at a
    rw [norm_mul,Complex.norm_exp,Complex.neg_re] at a
    have b := log_le_log (mul_pos p (exp_pos _)) a
    rw [log_mul p.ne' (exp_pos _).ne',log_mul q.ne' (exp_pos _).ne',log_exp,log_exp] at b
    linarith
  · let g (z : ℂ) := dslope D.ψ 0 z * Complex.exp (P z)
    have d : DifferentiableOn ℂ g D.U :=
      ((Complex.differentiableOn_dslope (D.ho.mem_nhds D.zero)).mpr D.dp).mul
        hd.cexp.differentiableOn
    have v (z : ℂ) : ‖z‖*‖g z‖ = ‖D.ψ z‖*exp (P z).re := by
      have eq := sub_smul_dslope D.ψ 0 z
      rw [D.origin,sub_zero,sub_zero,smul_eq_mul] at eq
      unfold g
      rw [norm_mul,← mul_assoc,← norm_mul,eq,Complex.norm_exp]
    have a : ‖g x‖ ≤ exp e := by
      refine weighted_maximum D.ho D.hb d (m := fun z => exp (P z).re)
        (Real.continuous_exp.comp (Complex.continuous_re.comp hd.continuous)) ?_ ?_ D.zero hx
      · intro z hz
        rw [v]
        have t := D.image hz
        rw [mem_ball,dist_zero_right] at t
        exact mul_le_of_le_one_left (exp_pos _).le t.le
      · intro z hz
        rw [← le_log_iff_exp_le (mul_pos (n z hz) (exp_pos _)),
          log_mul (n z hz).ne' (exp_pos _).ne',log_exp]
        linarith [(abs_le.mp (edge z hz)).1]
    have b := mul_le_mul_of_nonneg_left a p.le
    rw [v] at b
    have r := log_le_log (mul_pos q (exp_pos _)) b
    rw [log_mul q.ne' (exp_pos _).ne',log_mul p.ne' (exp_pos _).ne',log_exp,log_exp] at r
    linarith

#print axioms transfer
end DiskChart
end
end Passive.Aperture
