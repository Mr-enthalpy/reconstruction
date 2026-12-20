import Passive.PhaseApprox
import Passive.PhaseChart

namespace Passive.Aperture.Centered
noncomputable section
open Real Coherent
variable (A : Centered) {b ε : ℝ}

def first (b : ℝ) := (A.l-b^2)*A.η + (-seriesJ (-b))*A.t

def model (S : Finset ℤ) (z : ℂ) :=
  (A.η:ℂ)*(z^2-A.l)+(A.t:ℂ)*liftPoly S z

theorem model_re (S : Finset ℤ) (z : ℂ) :
    (A.model S z).re = A.η*((z^2).re-A.l)+A.t*(liftPoly S z).re := by
  simp only [model,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re]

theorem first_bound (hb : 0 < b) (hu : b ≤ 1/4) :
    |A.first b| ≤ (1+|seriesJ (-b)|)*A.scale := by
  have f : |A.l-b^2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [A.flux.1,A.flux.2]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg A.eta,add_mul]
  exact add_le_add (mul_le_mul f A.bounds.2.2.1 A.eta zero_le_one)
    (mul_le_mul_of_nonneg_left A.bounds.2.2.2.1 (abs_nonneg _))

theorem controlled {x y : ℝ} (he : 0 ≤ ε) (hx : |x-y| ≤ ε) :
    |A.t*x-A.t*y| ≤ ε*A.scale := by
  rw [← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul hx A.bounds.2.2.2.1 (abs_nonneg _) he

def charts (D : DiskChart) (b : ℝ) :=
  -↑b ∈ D.U ∧ ∀ z ∈ frontier D.U, ∃ w : ℂ, ‖w‖ = 1 ∧ A.curve w = z

theorem interior (hb : 0 < b) (hu : b ≤ 1/4) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ (A : Centered) (D : DiskChart), A.charts D b →
      A.h < u → A.scale < u →
      |log (‖D.ψ (-↑b)‖/b) - A.first b| ≤ ε*A.scale := by
  have ep : 0 < ε/5 := by positivity
  obtain ⟨S,r,t⟩ := approximation hb hu ep
  obtain ⟨d,p,a⟩ := nearby ep S
  refine ⟨min (min (1/100) (ε/15000)) (d/23),by positivity,?_⟩
  intro B D c h s
  simp only [lt_min_iff] at h s
  have m := B.bounds.2.1
  have hd : Differentiable ℂ (B.model S) := by
    have := lift_cont S
    unfold model
    fun_prop
  have bar : ∀ z ∈ frontier D.U,
      |log ‖z‖-(B.model S z).re| ≤ 4*(ε/5*B.scale) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := c.2 z hz
    obtain ⟨v,l⟩ := B.radial hw h.1.1.le s.1.1.le
    obtain ⟨j,k⟩ := a w (B.curve w) hw (by linarith [s.2])
    have i := abs_le.mp (l.trans (mul_le_mul_of_nonneg_right
      (show 1500*(B.scale+B.h) ≤ ε/5 by linarith [h.1.2,s.1.2]) m))
    have g := abs_le.mp (B.controlled ep.le ((lift_error S hw).trans r))
    have f := abs_le.mp (B.controlled ep.le k)
    have e := mul_le_mul j B.bounds.2.2.1 B.eta ep.le
    rw [← abs_of_nonneg B.eta,← abs_mul,sub_mul] at e
    have y := abs_le.mp e
    rw [model_re,abs_le]
    constructor <;> linarith
  have n : (-↑b:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb.ne')
  have q := D.transfer c.1 n hd bar
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hb.le,model_re,neg_sq,
    ← Complex.ofReal_pow,Complex.ofReal_re] at q
  have f := abs_le.mp (B.controlled ep.le t)
  rw [first,abs_le]
  constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2]

#print axioms interior
end
end Passive.Aperture.Centered
