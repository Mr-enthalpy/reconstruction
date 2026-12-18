import Passive.NodeArcsine

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Arc Set
variable {a b D w : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {k m : ℕ} {g : ℝ → ℝ}

/-- Only the real projection of the circular law needs to be controlled.
The multiplier w allows a zero block and avoids normalizing small masses. -/
def Dom (μ : Measure ℝ) (g : ℝ → ℝ) (w D a b : ℝ) :=
  ∀ S : Set ℝ, MeasurableSet S →
    w * μ.real (g ⁻¹' S) ≤ D * law.real (point a b ⁻¹' S)

theorem Dom.box (h : Dom μ id 1 D a b) (ab : a < b) : ∀ᵐ x ∂μ, x ∈ Icc a b := by
  have e : point a b ⁻¹' (Icc a b)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t ht => ht (inside ab t)
  have q := h (Icc a b)ᶜ measurableSet_Icc.compl
  rw [e,measureReal_empty,mul_zero,one_mul,preimage_id] at q
  have l := le_antisymm q measureReal_nonneg
  rw [ae_iff]
  exact (ENNReal.toReal_eq_zero_iff _).mp l |>.resolve_right (measure_ne_top _ _)

theorem Dom.bound (h : Dom μ g w D a b) (ab : a < b) (hw : 0 ≤ w) (hd : 0 ≤ D)
    (t r : ℝ) {S : Set ℝ} (u : ∀ x ∈ S, |g x-t| ≤ r) :
    w * μ.real S ≤ D * (2*√(2/(b-a))*√r) := by
  let J := {x : ℝ | |x-t| ≤ r}
  have v : S ⊆ g ⁻¹' J := fun x hx => u x hx
  have hj : MeasurableSet J := measurableSet_le (by fun_prop) measurable_const
  exact (mul_le_mul_of_nonneg_left (measureReal_mono v) hw).trans
    ((h J hj).trans (mul_le_mul_of_nonneg_left (arcsine_mass ab t r) hd))

theorem small_of_dom (ab : a < b) {L H : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ H)
    (line : Dom μ id 1 L a b) (circle : Dom ν (fun x => (chart x).re) m H (-1) 1) :
    Small k m μ ν ((k:ℝ)*(L * (2*√(2/(b-a)))) + H*2) := by
  intro z _ r _ _
  have l := line.bound ab zero_le_one hl (-z.re) r (S := disk axis z r) (by
    intro x hx
    have p := (Complex.abs_re_le_norm (z-axis x)).trans hx
    simpa [axis,sub_eq_add_neg,add_comm] using p)
  have c := circle.bound (by norm_num) (by positivity) hh z.re r (S := disk chart z r) (by
    intro x hx
    rw [abs_sub_comm]
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (z-chart x)).trans hx)
  rw [one_mul] at l
  norm_num at c
  apply (add_le_add (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) k)) c).trans
  exact le_of_eq (by ring)

#print axioms Dom.box
#print axioms small_of_dom
end
end Passive.Nodes
