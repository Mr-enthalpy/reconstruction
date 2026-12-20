import Passive.Toeplitz.ToeplitzBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace Passive.Toeplitz
noncomputable section
open Finset MeasureTheory Arc Real
open scoped ComplexConjugate
variable {d n : ℕ} {a : ℂ → ℂ} {A : ℝ}

theorem circle_add (θ t : ℝ) : unitCircle (θ+t) = unitCircle t*unitCircle θ := by
  rw [add_comm,unitCircle,Complex.ofReal_add,mul_add,Complex.exp_add];rfl

theorem shift (g : ℂ → ℂ) (t : ℝ) :
    (∫ θ, g (unitCircle θ) ∂law) = ∫ θ, g (unitCircle t*unitCircle θ) ∂law := by
  have h : Function.Periodic (fun θ => g (unitCircle θ)) π := by
    intro θ
    have e : unitCircle π = 1 := by
      rw [unitCircle,show 2*Complex.I*π = 2*π*Complex.I by ring,Complex.exp_two_pi_mul_I]
    simp [circle_add,e]
  simp_rw [← circle_add,law,integral_smul_measure,← intervalIntegral.integral_of_le pi_pos.le]
  rw [intervalIntegral.integral_comp_add_right (fun θ => g (unitCircle θ)),zero_add,add_comm π,
    h.intervalIntegral_add_eq t 0,zero_add]

def spin (t : ℝ) (x : Ray.Space d) : Ray.Space d :=
  WithLp.toLp 2 fun i => unitCircle t ^ i.val*x i

theorem spin_norm (t : ℝ) (x : Ray.Space d) : ‖spin t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [spin,norm_pow,unit_norm]

theorem signal_spin (t : ℝ) (x : Ray.Space d) (z : ℂ) :
    signal (spin t x) z = signal x (unitCircle t*z) := by
  refine sum_congr rfl fun i _ => ?_
  change unitCircle t^i.val*x i*z^i.val = x i*(unitCircle t*z)^i.val
  rw [mul_pow];ring

theorem turn_symbol (p : Regular a) (t : ℝ) : Regular (fun z => a (unitCircle t*z)) := by
  unfold Regular
  simp_rw [← circle_add]
  exact (show Continuous (fun θ => a (unitCircle θ)) from p).comp
    (show Continuous (fun θ : ℝ => θ+t) by fun_prop)

theorem transport (p : Regular a) (t : ℝ) (x : Ray.Space d) (n : ℕ) :
    spin t (op p d n x) = op (turn_symbol p t) d n (spin t x) := by
  ext1 i
  change unitCircle t^i.val * coeff a x i.val = coeff (fun z => a (unitCircle t*z)) (spin t x) i.val
  unfold coeff
  rw [shift (fun z => a z*signal x z*conj (z^i.val)) t,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun θ => ?_
  dsimp only
  have h : unitCircle t^i.val*conj (unitCircle t^i.val) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,unit_norm];simp
  rw [signal_spin,mul_pow,map_mul]
  linear_combination a (unitCircle t*unitCircle θ)*signal x (unitCircle t*unitCircle θ)*
    conj (unitCircle θ^i.val)*h

def Slope (a : ℂ → ℂ) (A : ℝ) :=
  ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖a z-a w‖ ≤ A*‖z-w‖

theorem commute (p : Regular a) (s : Slope a A) (t : ℝ) (x : Ray.Space d) (n : ℕ) :
    ‖op p d n (spin t x)-spin t (op p d n x)‖ ≤ A*‖unitCircle t-1‖*‖x‖ := by
  rw [transport,← spin_norm t x]
  apply op_diff
  intro z h
  have u := s z (unitCircle t*z) h (by rw [norm_mul,unit_norm,h,one_mul])
  rwa [norm_sub_rev z,← sub_one_mul,norm_mul,h,mul_one] at u

#print axioms commute
end
end Passive.Toeplitz
