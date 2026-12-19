import Passive.SweepMoment

namespace Passive.Sweep
noncomputable section
open Real
variable {z v : ℂ}

def halfRoot (z : ℂ) : ℝ := √((‖z‖+z.re)/2)
def root (z : ℂ) : ℂ := ⟨halfRoot z,z.im/(2*halfRoot z)⟩

theorem half_pos (h : 0 < z.re) : 0 < halfRoot z :=
  sqrt_pos.mpr (by positivity)

theorem square (h : 0 < z.re) : root z ^ 2 = z := by
  have p := half_pos h
  have q : halfRoot z ^ 2 = (‖z‖+z.re)/2 := sq_sqrt (by positivity)
  have e : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  rw [pow_two]
  apply Complex.ext
  · change halfRoot z * halfRoot z - z.im/(2*halfRoot z)*(z.im/(2*halfRoot z)) = z.re
    field_simp
    linear_combination e + (4*halfRoot z^2 + 2*‖z‖ - 2*z.re)*q
  · change halfRoot z * (z.im/(2*halfRoot z)) + z.im/(2*halfRoot z) * halfRoot z = z.im
    field_simp
    ring

theorem root_cont (h : 0 < z.re) : ContinuousAt root z := by
  have e : root = fun w => (halfRoot w:ℂ) + ((w.im/(2*halfRoot w):ℝ):ℂ)*Complex.I := by
    funext w
    exact (Complex.re_add_im (root w)).symm
  have q : Continuous halfRoot := by unfold halfRoot; fun_prop
  rw [e]
  have ne : 2*halfRoot z ≠ 0 := by have := half_pos h; positivity
  fun_prop (disch := assumption)

def small (v : ℂ) := v / (1+root (1-v^2))

theorem right (h : ‖v‖ < 1) : 0 < (1-v^2).re := by
  have p := Complex.re_le_norm (v^2)
  rw [norm_pow] at p
  rw [Complex.sub_re,Complex.one_re]
  nlinarith [norm_nonneg v]

theorem denominator (z : ℂ) : 1 ≤ ‖1+root z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.one_re]
  exact le_add_of_nonneg_right (sqrt_nonneg _)

theorem small_norm (v : ℂ) : ‖small v‖ ≤ ‖v‖ := by
  rw [small,norm_div]
  exact div_le_self (norm_nonneg _) (denominator _)

theorem small_cont (h : ‖v‖ < 1) : ContinuousAt small v := by
  have g : ContinuousAt (fun w : ℂ => root (1-w^2)) v :=
    (root_cont (right h)).comp (f := fun w : ℂ => 1-w^2) (by fun_prop : ContinuousAt (fun w : ℂ => 1-w^2) v)
  exact continuousAt_id.div (continuousAt_const.add g)
    (norm_pos_iff.mp (zero_lt_one.trans_le (denominator _)))

theorem quadratic (h : ‖v‖ < 1) : v*(1+small v^2) = 2*small v := by
  have ne := norm_pos_iff.mp (zero_lt_one.trans_le (denominator (1-v^2)))
  unfold small
  field_simp
  linear_combination v*(square (right h))

#print axioms square
#print axioms quadratic
end
end Passive.Sweep
