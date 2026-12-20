import Passive.MomentExpansion
import Passive.PixelIntegral
import Passive.Phase

/-! Absolute and uniform estimates for the two physical Laurent series in (50). -/
namespace Passive.Aperture
noncomputable section
open Finset Filter MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ} {w : ℂ}

def wave (a : ℤ → ℝ) (w : ℂ) (j : ℤ) : ℂ := a j * w^j
def symbol (a : ℤ → ℝ) (w : ℂ) := ∑' j, wave a w j

theorem wave_norm (hw : ‖w‖ = 1) (a : ℤ → ℝ) (j : ℤ) :
    ‖wave a w j‖ = |a j| := by
  simp [wave,norm_zpow,hw]

theorem profile_mass : Summable (fun j => |profile j|) ∧ ∑' j, |profile j| ≤ 10 := by
  have v := pair_control (g := profile) zero_le_one fun j => by simpa using profile_bound j
  exact ⟨v.1,by simpa using v.2.1⟩

theorem wave_control {a : ℤ → ℝ} (hw : ‖w‖ = 1) (hs : Summable (fun j => |a j|)) :
    Summable (wave a w) ∧ ‖symbol a w‖ ≤ ∑' j, |a j| := by
  have e : (fun j => ‖wave a w j‖) = (fun j => |a j|) := funext (wave_norm hw a)
  rw [← e] at hs ⊢
  exact ⟨hs.of_norm,norm_tsum_le_tsum_norm hs⟩

theorem light_symbol (p : Supported μ h) (hw : ‖w‖ = 1) :
    Summable (wave (power μ) w) ∧ ‖symbol (power μ) w-1‖ ≤ 40*second μ := by
  let a j := power μ j-spike j
  have f (S : Finset ℤ) : ∑ j ∈ S, |a j| ≤ 40*second μ := by
    apply (sum_le_sum (s := S) fun i _ => power_error p i).trans
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (by linarith [weight_finite S]) (moment_bounds p).1
  have s := summable_of_sum_le (fun i => abs_nonneg (a i)) f
  have u := wave_control hw s
  have b : HasSum (wave spike w) 1 := by
    convert hasSum_ite_eq (0:ℤ) (1:ℂ) using 1
    ext1 j
    by_cases e : j = 0 <;> simp [wave,spike,e]
  have eq : wave (power μ) w = fun j => wave a w j + wave spike w j := by
    ext1 j
    simp [wave,a,sub_mul]
  refine ⟨by rw [eq];exact u.1.add b.summable,?_⟩
  rw [symbol,eq,u.1.tsum_add b.summable,b.tsum_eq,add_sub_cancel_right]
  exact u.2.trans (le_of_tendsto s.hasSum (Eventually.of_forall f))

theorem fringe_symbol (p : Supported μ h) (hw : ‖w‖ = 1) (hc : mean μ = 0) :
    Summable (wave (interference μ) w) ∧
    ‖symbol (interference μ) w-(second μ:ℂ)*symbol profile w‖ ≤ 180*h*second μ := by
  let a j := cross μ j-profile j
  have hn := (abs_nonneg _).trans (mean_le p)
  have s := pair_control (g := a) (by positivity : 0 ≤ 18*h) (cross_error p)
  have u := wave_control hw s.1
  have v := wave_control hw profile_mass.1
  have eq : wave (interference μ) w =
      fun j => (second μ:ℂ)*(wave a w j+wave profile w j) := by
    ext1 j
    simp [wave,exact_cross p,hc,a,sub_mul,mul_assoc]
  refine ⟨by rw [eq]; exact (u.1.add v.1).mul_left _,?_⟩
  rw [symbol,eq,tsum_mul_left,u.1.tsum_add v.1,symbol,mul_add,add_sub_cancel_right,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (moment_bounds p).1]
  exact (mul_le_mul_of_nonneg_left (u.2.trans s.2.1) (moment_bounds p).1).trans (by apply le_of_eq;ring)

#print axioms light_symbol
#print axioms fringe_symbol
end
end Passive.Aperture
