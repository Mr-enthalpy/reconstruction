import Passive.Coordinates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Removing a mean-zero first moment before averaging the interference
term. The only analytic input here is f(u) = 1 + u² R(u). -/
namespace Passive.Coherent
noncomputable section
open Finset
variable {m u s f R : ℝ}

theorem order_center (hf : f = 1+u^2*R) (hm : m^2 = 1)
    (den : 2*m+u ≠ 0) (s : ℝ) :
    2*u*f/(2*m+u) - s*(m*f-m*u^2*f/(2*m+u)^2) =
      (u-s)*m + u^2*(-m*f/(2*m+u)+m*u*R-s*m*(R-f/(2*m+u)^2)) := by
  subst f
  field_simp
  ring_nf
  simp only [show m^3 = m by rw [pow_succ,hm,one_mul],hm]
  ring

theorem order_tail (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (s u f : ℝ) :
    2*u^2*f/(p*q)-s*(u^2*f/p^2-u^2*f/q^2) =
      u^2*(2*f/(p*q)-s*(f/p^2-f/q^2)) := by
  field_simp

variable {ι : Type} {I : Finset ι} {w v T h : ι → ℝ} {r D e : ℝ}

theorem centered_sum_identity (mass : ∑ i ∈ I, w i = 1) (mean : ∑ i ∈ I, w i*v i = s)
    (decomp : ∀ i ∈ I, T i = (v i-s)*m+(v i)^2*h i) :
    ∑ i ∈ I, w i*T i = ∑ i ∈ I, w i*(v i)^2*h i := by
  calc
    _ = ∑ i ∈ I, ((w i*v i-w i*s)*m+w i*(v i)^2*h i) := by
      apply sum_congr rfl
      intro i hi
      rw [decomp i hi]
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,sum_sub_distrib,mean,← sum_mul,mass,
      one_mul,sub_self,zero_mul,zero_add]

theorem average_bound (mass : ∑ i ∈ I, w i = 1) (mean : ∑ i ∈ I, w i*v i = s)
    (moment : ∑ i ∈ I, w i*(v i)^2 = r) (hr : 0 < r)
    (pos : ∀ i ∈ I, 0 ≤ w i) (decomp : ∀ i ∈ I, T i = (v i-s)*m+(v i)^2*h i)
    (small : ∀ i ∈ I, |h i - D| ≤ e) :
    |(∑ i ∈ I, w i*T i)/r - D| ≤ e := by
  rw [centered_sum_identity mass mean decomp,div_sub' hr.ne',abs_div,abs_of_pos hr,
    div_le_iff₀ hr]
  have eq : ∑ i ∈ I, w i*(v i)^2*(h i-D) =
      (∑ i ∈ I, w i*(v i)^2*h i) - r*D := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,moment]
  rw [← eq,mul_comm e r,← moment,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hn := mul_nonneg (pos i hi) (sq_nonneg (v i))
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (small i hi) hn

def meanFromOdd (a y₁ y₂ : ℝ) := (-9*y₂/8+(y₁+9*y₂/32)/a)/2
def skewFromOdd (a y₁ y₂ : ℝ) := (-9*y₂/8-(y₁+9*y₂/32)/a)/2

/-- Uniformly stable even when one odd coefficient vanishes. -/
theorem odd_inverse {a y₁ y₂ s v e : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e)
    (lo : |y₁-((1/4-a)*v+(1/4+a)*s)| ≤ e)
    (hi : |y₂+8/9*(s+v)| ≤ e) :
    |meanFromOdd a y₁ y₂-s| ≤ 2*e ∧ |skewFromOdd a y₁ y₂-v| ≤ 2*e := by
  have hp : 0 < a := by linarith
  obtain ⟨p,q⟩ := abs_le.mp lo
  obtain ⟨j,k⟩ := abs_le.mp hi
  have diff : |(y₁+9*y₂/32)/a-(s-v)| ≤ 2*e := by
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h := mul_le_mul_of_nonneg_left ha he
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨f,g⟩ := abs_le.mp diff
  unfold meanFromOdd skewFromOdd
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

#print axioms odd_inverse
#print axioms order_center
#print axioms order_tail
#print axioms average_bound
end
end Passive.Coherent
