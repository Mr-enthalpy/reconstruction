import Passive.OvalSquares
import Passive.OvalTrial

namespace Passive.Ellipse
noncomputable section
open Charge MeasureTheory
variable {e r : ℝ}

theorem cap_shift (n : ℕ) (a : |r| ≤ 1) (s t : ℝ) :
    cut n r s t ≤ cap (n+1) (-(s:ℂ)) (-(t:ℂ)) + r ∧
    cap n (-(s:ℂ)) (-(t:ℂ)) + r ≤ cut (n+1) r s t := by
  have g (m : ℕ) : cap m (-(s:ℂ)) (-(t:ℂ)) = cut m 0 s t := by
    rw [cap,cut,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simp
  rw [g,g]
  rw [abs_le] at a
  by_cases h : s=t
  · subst t; simp only [cut_same]; push_cast; constructor <;> linarith
  simp only [cut_off h,min_add]
  push_cast
  constructor <;> apply min_le_min <;> linarith

namespace Segment
variable (I : Segment e) (μ : Measure I.X) [IsProbabilityMeasure μ]

def negative : C(I.X,ℂ) := ⟨fun x => -(x.val:ℂ),by fun_prop⟩

def raw (n : ℕ) := ∫ z, kernel I.negative I.negative n z ∂μ.prod μ

theorem clipped_split (n : ℕ) :
    (∫ z, I.oval n z ∂μ.prod μ) ≤ I.raw μ (n+1)+I.correction μ ∧
    I.raw μ n + I.correction μ ≤ ∫ z, I.oval (n+1) z ∂μ.prod μ := by
  have q (z : I.X × I.X) : |I.reg z| ≤ 1 :=
    (remainder (I.range z.1.property) (I.range z.2.property) zero_le_one le_rfl).trans (by norm_num)
  have g (j : ℕ) : I.raw μ j + I.correction μ =
      ∫ z, kernel I.negative I.negative j z + I.reg z ∂μ.prod μ :=
    (integral_add (integ (kernel I.negative I.negative j).continuous) (integ I.reg.continuous)).symm
  rw [g,g]
  constructor
  · exact integral_mono (integ (I.oval n).continuous)
      ((integ (kernel I.negative I.negative (n+1)).continuous).add (integ I.reg.continuous))
      (fun z => (cap_shift n (q z) z.1.val z.2.val).1)
  · exact integral_mono ((integ (kernel I.negative I.negative n).continuous).add
      (integ I.reg.continuous)) (integ (I.oval (n+1)).continuous)
      (fun z => (cap_shift n (q z) z.1.val z.2.val).2)

theorem split_iff (B : ℝ) :
    (∀ n, (∫ z, I.oval n z ∂μ.prod μ) ≤ B) ↔ ∀ n, I.raw μ n + I.correction μ ≤ B :=
  ⟨fun h n => (I.clipped_split μ n).2.trans (h _),
    fun h n => (I.clipped_split μ n).1.trans (h _)⟩

#print axioms split_iff
end Segment
end
end Passive.Ellipse
