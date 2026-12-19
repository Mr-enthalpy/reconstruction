import Passive.SweepMap

namespace Passive.Sweep
noncomputable section
open Real Cosine MeasureTheory Arc
variable {a b : ℝ} {z r : ℂ}

theorem near_one (hr : ‖r‖ ≤ 1/6) (x : ℝ) : |series r x-1| ≤ 2/5 := by
  have h := (hasSum_nat_add_iff' 1).mpr (sum (r := r) (by linarith) x)
  have g := (hasSum_nat_add_iff' 1).mpr
    (hasSum_geometric_of_lt_one (norm_nonneg r) (by linarith : ‖r‖ < 1))
  have b := g.mul_left 2
  have m (j : ℕ) : |2*(r^j).re*wave j x| ≤ 2*‖r‖^j := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    rw [← norm_pow]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
  have p := le_of_tendsto_of_tendsto' h b (fun s => Finset.sum_le_sum (fun j _ => (le_abs_self _).trans (m (j+1))))
  have q := le_of_tendsto_of_tendsto' (HasSum.neg h) b (fun s => Finset.sum_le_sum (fun j _ => (neg_le_abs _).trans (m (j+1))))
  simp [wave] at p q
  have e : (1-‖r‖)⁻¹ ≤ 6/5 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [abs_le]
  constructor <;> linarith

theorem unit_pole (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    ‖pole a b z‖ ≤ 1/6 := (small_norm _).trans (initial_bound lo ab hi hz)

theorem density (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hz : ‖z‖ = 1) :
    let f := fun y : Phase => Nodes.density (branch a b) z (point a b y.val)
    (∀ y, |f y - 1| ≤ 2/5) ∧ (∫ y, f y ∂angles) = 1 ∧
    ∀ j : ℕ, (∫ y, f y * wave j y.val ∂angles) = (pole a b z ^ j).re := by
  have h := unit_pole lo ab hi hz
  dsimp only
  simp_rw [jacobi lo ab hi hz]
  exact ⟨fun _ => near_one h _,normalized (by linarith),moment (by linarith)⟩

def arc (a b : ℝ) (p : Phase × Phase) :=
  Nodes.density (branch a b) (phase p.1.val) (point a b p.2.val)

theorem unit_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem arc_cont (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) : Continuous (arc a b) := by
  have hf : Continuous (fun p : Phase × Phase => phase p.1.val) := by unfold phase; fun_prop
  have h : Continuous (fun p : Phase × Phase => pole a b (phase p.1.val)) :=
    continuous_iff_continuousAt.mpr (fun p =>
      (pole_cont lo ab hi (unit_phase p.1.val)).comp (f := fun p : Phase × Phase => phase p.1.val) (hf.continuousAt (x := p)))
  have e : arc a b = fun p => series (pole a b (phase p.1.val)) p.2.val :=
    funext fun p => jacobi lo ab hi (unit_phase _) _
  rw [e]
  have ne (p : Phase × Phase) : den (pole a b (phase p.1.val)) p.2.val ≠ 0 := by
    have q : ‖pole a b (phase p.1.val)‖ < 1 := by linarith [unit_pole lo ab hi (unit_phase p.1.val)]
    rw [factor]
    exact mul_ne_zero (nonzero q _) (nonzero q _)
  have hd : Continuous (fun p : Phase × Phase => den (pole a b (phase p.1.val)) p.2.val) := by
    unfold den
    fun_prop
  exact Complex.continuous_re.comp ((continuous_const.sub (h.pow 2)).div hd ne)

#print axioms density
#print axioms arc_cont
end
end Passive.Sweep
