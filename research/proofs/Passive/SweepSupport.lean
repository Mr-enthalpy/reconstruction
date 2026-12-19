import Passive.SweepMatch

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Set Arc Nodes
variable {E : Band} {k m : ℕ}

theorem Match.on_arc (s : E.Match k m) :
    ∀ᵐ x ∂s.rest.pair, -(chart x).re ≤ s.arc.val := by
  by_cases l : s.arc = rightEnd
  · rw [l]
    apply Filter.Eventually.of_forall
    intro x
    change -(chart x).re ≤ 1
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (Nodes.on_circle x).le)
  have e := s.rest.project (Iio (-s.arc.val)) measurableSet_Iio
  have p : (∫ x in proj ⁻¹' Iio (-s.arc.val), s.rest.val x ∂angles) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    change -cos x.val < -s.arc.val at hx
    exact s.support _ l (neg_lt_neg_iff.mp hx).le
  have n := (ENNReal.toReal_eq_zero_iff _).mp (e.trans p) |>.resolve_right
    (measure_ne_top s.rest.pair _)
  rw [ae_iff]
  apply measure_mono_null _ n
  intro x hx
  change (chart x).re < -s.arc.val
  exact lt_neg.mpr (lt_of_not_ge hx)

def candidate (E : Band) {k m : ℕ} (s : E.Match k m) := actual k m (E.μ s.arc) s.rest.pair

theorem estimate (E : Band) {L : ℝ} (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ {k m : ℕ} (s : E.Match k m) {A B : ℝ},
      0 < k → (k:ℝ)+m ≤ L*k →
      (∀ᵐ t ∂volume.restrict (Icc E.a E.b), E.candidate s (axis t) = A) →
      (∀ᵐ θ ∂volume, E.candidate s (unitCircle θ) ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → -z.re ≤ s.arc.val → B ≤ E.candidate s z) →
      let R := exp (-(k:ℝ)*Long.Q E.a E.b ((k:ℝ)/(k+m:ℕ)))
      let P := ((k:ℝ)+1)^p
      let n := k+1+m
      R/P ≤ best (Icc E.a E.b) k n ∧
      best (Icc E.a E.b) k n ≤ fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ∧
      fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ≤ P*R := by
  obtain ⟨p,h⟩ := equation33_ae E.lo E.ab E.hi hL
  refine ⟨p,?_⟩
  intro k m s A B hk cap line circle touch
  exact h hk cap s.laws line circle (s.on_arc.mono fun x hx => touch _ (Nodes.on_circle x) hx)

#print axioms Match.on_arc
#print axioms estimate
end
end Passive.Sweep.Band
