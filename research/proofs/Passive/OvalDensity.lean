import Passive.OvalAverage

namespace Passive.Ellipse
noncomputable section
open MeasureTheory Charge
open scoped ComplexConjugate

def envelope (j : ℕ) : ℝ := if j = 0 then 65/256 else 2*(65/256)^(j+1)

theorem env_sum : HasSum envelope (65/256+2*(65/256)^2/(1-65/256)) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,show envelope 0 = 65/256 by simp [envelope]]
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 65/256)
    (by norm_num)).mul_left (2*(65/256)^2) using 1
  · funext n
    rw [envelope,if_neg (by omega),show n+1+1=n+2 by omega,pow_add]
    ring
  · norm_num

structure Spectrum where
  val : ℕ → ℝ
  bd : ∀ j, |val j| ≤ envelope j

def source {e s : ℝ} (a : Range e s) : Spectrum where
  val j := P e s (j+1)/(1+e^(j+1))
  bd j := by
    have l := a.lo
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+e^(j+1))]
    apply (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (pow_nonneg l _))).trans
    rw [envelope]
    split
    · subst j; simpa [P,abs_of_nonneg a.left] using a.right
    · exact bound a _

namespace Spectrum
variable (A : Spectrum)

def mode (j : ℕ) (x : Angle) := A.val j * (2 * co (j+1) x)
def density (x : Angle) := 1 + ∑' j, A.mode j x

theorem major (j : ℕ) (x : Angle) : ‖A.mode j x‖ ≤ 2*envelope j := by
  unfold mode
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_comm 2 (envelope j)]
  exact mul_le_mul (A.bd _) (mul_le_of_le_one_right (by norm_num) (co_le _ _))
    (by positivity) ((abs_nonneg _).trans (A.bd _))

theorem sums (x : Angle) : HasSum (fun j => A.mode j x) (A.density x - 1) := by
  rw [density,add_sub_cancel_left]
  exact (Summable.of_norm_bounded (env_sum.summable.mul_left 2) (fun j => A.major j x)).hasSum

theorem density_range (x : Angle) : 1/10 ≤ A.density x ∧ A.density x ≤ 19/10 := by
  have m := (A.sums x).norm_le_of_bounded (env_sum.mul_left 2) (fun j => A.major j x)
  rw [Real.norm_eq_abs,abs_le] at m
  constructor <;> linarith

@[fun_prop] theorem continuous : Continuous A.density := by
  apply continuous_const.add
  exact continuous_tsum (fun j => by unfold mode; fun_prop)
    (env_sum.summable.mul_left 2) A.major

theorem test {f : Angle → ℝ} (c : Continuous f) (b : ∀ x, |f x| ≤ 1) :
    HasSum (fun j => A.val j * ∫ x, 2*co (j+1) x*f x ∂uniform)
      ((∫ x, A.density x*f x ∂uniform) - ∫ x, f x ∂uniform) := by
  let F (j : ℕ) (x : Angle) := A.mode j x * f x
  have g (j) : Continuous (F j) := by unfold F mode; fun_prop
  have l (j x) : ‖F j x‖ ≤ 2*envelope j := by
    unfold F
    rw [norm_mul,Real.norm_eq_abs (f x)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b x)).trans (A.major j x)
  have t := sum_avg (μ := uniform) g (env_sum.summable.mul_left 2) l
    (f := fun x => A.density x*f x-f x) (fun x => by
      simpa only [sub_mul,one_mul,F] using (A.sums x).mul_right (f x))
  have eq (j) : (∫ x, F j x ∂uniform) = A.val j * ∫ x, 2*co (j+1) x*f x ∂uniform := by
    simp only [F,mode,mul_assoc,integral_const_mul]
  simp_rw [eq] at t
  rwa [integral_sub (integ (A.continuous.mul c)) (integ c)] at t

#print axioms density_range
#print axioms test
end Spectrum
end
end Passive.Ellipse
