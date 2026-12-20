import Passive.PhaseRadial

namespace Passive.Aperture
noncomputable section
open Real MeasureTheory

structure Centered where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  h : ℝ
  p : Supported μ h
  hc : mean μ = 0
  η : ℝ
  q : ℝ
  l : ℝ
  eta : 0 ≤ η
  flux : l ∈ Set.Icc (0:ℝ) 1

attribute [instance] Centered.prob

namespace Centered
variable (A : Centered)

def t := A.q * second A.μ
def scale := A.η + |A.t|
def curve (w : ℂ) := (w+A.η/w+A.q*quotient A.μ w)/(1+(A.l:ℂ)*A.η)
def shift (w : ℂ) := (A.η:ℂ)*(w^2)⁻¹+A.q*(quotient A.μ w/w)

theorem bounds :
    0 ≤ A.h ∧ 0 ≤ A.scale ∧ A.η ≤ A.scale ∧ |A.t| ≤ A.scale ∧
    0 ≤ A.l*A.η ∧ A.l*A.η ≤ A.scale := by
  have e := A.eta
  have f := A.flux
  unfold scale
  exact ⟨(abs_nonneg _).trans (mean_le A.p),by positivity,by simp,by linarith,
    mul_nonneg f.1 e,by nlinarith [f.2,abs_nonneg A.t]⟩

variable {w : ℂ}

theorem curve_eq (hw : ‖w‖ = 1) :
    A.curve w = w*(1+A.shift w)/(↑(1+A.l*A.η : ℝ)) := by
  have : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  unfold curve shift
  push_cast
  congr 1
  field_simp
  ring

theorem shift_estimate (hw : ‖w‖ = 1) (hs : A.h ≤ 1/100) :
    ‖A.shift w‖ ≤ 22*A.scale ∧
    |(A.shift w).re - (A.η*(w^2).re + A.t*(symbol profile w/w).re)| ≤ 1200*A.h*A.scale := by
  obtain ⟨_,a,b⟩ := quotient_control A.p A.hc hs hw
  have e := A.eta
  have t' : |A.t| = |A.q| *second A.μ := by rw [t,abs_mul,abs_of_nonneg (moment_bounds A.p).1]
  constructor
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_div,norm_inv,norm_pow,hw,one_pow,inv_one,div_one,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e,scale,t']
    linarith [mul_le_mul_of_nonneg_left b (abs_nonneg A.q)]
  · let z := (A.q:ℂ)*((quotient A.μ w-(second A.μ:ℂ)*symbol profile w)/w)
    have eq : (A.shift w).re - (A.η*(w^2).re + A.t*(symbol profile w/w).re) = z.re := by
      unfold shift z t
      rw [sub_div,mul_div_assoc]
      simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re,
        Complex.inv_re (w^2),Complex.normSq_eq_norm_sq,norm_pow,hw,one_pow,div_one]
      ring
    rw [eq]
    apply (Complex.abs_re_le_norm _).trans
    unfold z
    rw [norm_mul,norm_div,hw,div_one,Complex.norm_real,Real.norm_eq_abs]
    have s : |A.t| ≤ A.scale := A.bounds.2.2.2.1
    rw [t'] at s
    linarith [mul_le_mul_of_nonneg_left a (abs_nonneg A.q),mul_le_mul_of_nonneg_left s A.bounds.1]

theorem radial (hw : ‖w‖ = 1) (hs : A.h ≤ 1/100) (hd : A.scale ≤ 1/100) :
    ‖A.curve w-w‖ ≤ 23*A.scale ∧
    |log ‖A.curve w‖ - (A.η*((w^2).re-A.l)+A.t*(symbol profile w/w).re)| ≤
      1500*(A.scale+A.h)*A.scale := by
  obtain ⟨hn,d,_,_,l,u⟩ := A.bounds
  obtain ⟨s,m⟩ := A.shift_estimate hw hs
  have g : 0 < 1+A.l*A.η := by linarith
  have gn := Complex.ofReal_ne_zero.mpr g.ne'
  rw [A.curve_eq hw]
  constructor
  · rw [div_sub' gn,norm_div,Complex.norm_real,Real.norm_of_nonneg g.le,div_le_iff₀ g]
    have eq : w*(1+A.shift w) - ↑(1+A.l*A.η : ℝ)*w = w*(A.shift w-↑(A.l*A.η : ℝ)) := by
      push_cast;ring
    rw [eq,norm_mul,hw,one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg l]
    nlinarith [mul_nonneg l d]
  · have b := abs_le.mp (radial_log (z := A.shift w) (by linarith))
    have c := radial_log (z := ↑(A.l*A.η : ℝ)) (by
      rw [Complex.norm_real,Real.norm_of_nonneg l];linarith)
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg g.le,
      Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg l] at c
    have pos : 0 < ‖1+A.shift w‖ := by
      have a := abs_norm_sub_norm_le (1+A.shift w) 1
      rw [add_sub_cancel_left,norm_one] at a
      linarith [(abs_le.mp a).1]
    rw [norm_div,norm_mul,hw,one_mul,Complex.norm_real,Real.norm_of_nonneg g.le,log_div pos.ne' g.ne']
    have i := abs_le.mp c
    have j := abs_le.mp m
    have v := pow_le_pow_left₀ (norm_nonneg _) s 2
    have y := pow_le_pow_left₀ l u 2
    rw [abs_le]
    constructor <;> nlinarith [i.1,i.2,j.1,j.2,b.1,b.2,mul_nonneg hn d]

#print axioms radial
end Centered
end
end Passive.Aperture
