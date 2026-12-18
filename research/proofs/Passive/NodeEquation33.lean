import Passive.NodeUniform

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Arc Set Long
variable {a b L : ℝ}

/-- One exponent for all arrays and all solutions of the sweep and contact equations.
No input identifying the potential constants, bounding small disks or spacing the grid. -/
theorem equation33 (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ {k m : ℕ} {μ ν : Measure ℝ} {ξ : Measure ℂ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      {branch : ℂ → ℂ} {A B : ℝ},
      0 < k → (k:ℝ)+m ≤ L*k →
      Swept a b k m μ ν ξ branch →
      (∀ t ∈ Icc a b, actual k m μ ν (axis t) = A) →
      (∀ θ, actual k m μ ν (unitCircle θ) ≤ B) →
      (∀ x, supported ν x → B ≤ actual k m μ ν (chart x)) →
      let R := exp (-(k:ℝ)*Q a b ((k:ℝ)/(k+m:ℕ)))
      let P := ((k:ℝ)+1)^p
      let n := k+1+m
      R/P ≤ best (Icc a b) k n ∧
      best (Icc a b) k n ≤ fixed (Icc a b) n (mid μ k) ∧
      fixed (Icc a b) n (mid μ k) ≤ P*R := by
  obtain ⟨p,hp⟩ := uniform_cost a b hL
  refine ⟨p,?_⟩
  intro k m μ ν ξ _ _ _ branch A B hk cap s line circle touch
  have g : Balance a b k m μ ν (costBound a b k m) A B :=
    ⟨(s.axis_dom lo ab hi).box ab,by unfold costBound; positivity,
      s.small lo ab hi,line,circle,touch⟩
  obtain ⟨l,q,u⟩ := theorem16 (n := k+1+m) rfl lo ab hi hk g
  obtain ⟨l',u'⟩ := hp k m hk cap
  refine ⟨le_trans (div_le_div_of_nonneg_left (exp_pos _).le ?_ l') l,q,u.trans ?_⟩
  · unfold loss costBound
    positivity
  · apply le_trans _ (mul_le_mul_of_nonneg_right u' (exp_pos _).le)
    push_cast
    exact le_of_eq (by ring)

#print axioms equation33
end
end Passive.Nodes
