import Passive.NodeContinuity
import Passive.NodeEquation33

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Arc Filter Topology
variable {a b A B : ℝ} {k m : ℕ} {μ ν : Measure ℝ} {ξ : Measure ℂ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {branch : ℂ → ℂ}

omit [IsProbabilityMeasure ν] in
theorem supported_contact {f : ℝ → ℝ} (hf : Continuous f)
    (ha : ∀ᵐ x ∂ν, B ≤ f x) (x : ℝ) (hx : supported ν x) : B ≤ f x := by
  by_contra! bad
  obtain ⟨δ,p,h⟩ := Metric.mem_nhds_iff.mp
    ((hf.tendsto x) (gt_mem_nhds bad))
  have null : ν (Ioc (x-δ) x) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ha)
    intro y hy
    apply not_le.mpr
    apply h
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have e := hx (x-δ) (by linarith)
  simp [measureReal_def,null] at e

theorem contact (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (s : Swept a b k m μ ν ξ branch)
    (line : ∀ᵐ t ∂volume.restrict (Icc a b), actual k m μ ν (axis t) = A)
    (circle : ∀ᵐ θ ∂volume, actual k m μ ν (unitCircle θ) ≤ B)
    (touch : ∀ᵐ x ∂ν, B ≤ actual k m μ ν (chart x)) :
    Balance a b k m μ ν (costBound a b k m) A B := by
  have u (x) (hx : x ∈ Icc a b) : ‖axis x‖ ≤ 1 := by
    rw [axis,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo.trans hx.1)]
    linarith [hx.2]
  have w := (s.axis_dom lo ab hi).box ab
  have p : 0 ≤ costBound a b k m := by unfold costBound; positivity
  have h := actual_continuous (s.small lo ab hi) p (w.mono u)
  refine ⟨w,p,s.small lo ab hi,?_,?_,?_⟩
  · have e : ContinuousOn (fun t => actual k m μ ν (axis t)) (Icc a b) :=
      h.comp (by unfold axis; fun_prop : ContinuousOn axis (Icc a b)) (fun x hx => u x hx)
    have q := Measure.eqOn_of_ae_eq (f := fun t => actual k m μ ν (axis t))
      (g := fun _ => A) line e continuousOn_const (by rw [interior_Icc,closure_Ioo ab.ne])
    exact fun _ ht => q ht
  · have e : Continuous (fun θ => actual k m μ ν (unitCircle θ)) :=
      h.comp_continuous (by unfold unitCircle; fun_prop : Continuous unitCircle)
        (fun θ => by simp [unitCircle,Complex.norm_exp])
    have q := Measure.eq_of_ae_eq (μ := (volume : Measure ℝ))
      (f := fun θ => max (actual k m μ ν (unitCircle θ)) B) (g := fun _ => B)
      (circle.mono fun _ hθ => max_eq_right hθ) (e.max continuous_const) continuous_const
    exact fun θ => max_eq_right_iff.mp (congrFun q θ)
  · have c : Continuous chart := by
      have e : chart = fun x => (((1-x^2)/(1+x^2):ℝ):ℂ) + (((2*x)/(1+x^2):ℝ):ℂ)*Complex.I := by
        funext x
        exact (Complex.re_add_im (chart x)).symm
      rw [e]
      fun_prop (disch := intro x; positivity)
    exact supported_contact (h.comp_continuous c (fun i => (on_circle i).le)) touch

theorem equation33_ae {L : ℝ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ {k m : ℕ} {μ ν : Measure ℝ} {ξ : Measure ℂ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      {branch : ℂ → ℂ} {A B : ℝ},
      0 < k → (k:ℝ)+m ≤ L*k →
      Swept a b k m μ ν ξ branch →
      (∀ᵐ t ∂volume.restrict (Icc a b), actual k m μ ν (axis t) = A) →
      (∀ᵐ θ ∂volume, actual k m μ ν (unitCircle θ) ≤ B) →
      (∀ᵐ x ∂ν, B ≤ actual k m μ ν (chart x)) →
      let R := exp (-(k:ℝ)*Long.Q a b ((k:ℝ)/(k+m:ℕ)))
      let P := ((k:ℝ)+1)^p
      let n := k+1+m
      R/P ≤ best (Icc a b) k n ∧
      best (Icc a b) k n ≤ fixed (Icc a b) n (mid μ k) ∧
      fixed (Icc a b) n (mid μ k) ≤ P*R := by
  obtain ⟨p,h⟩ := equation33 lo ab hi hL
  refine ⟨p,?_⟩
  intro k m μ ν ξ _ _ _ branch A B hk cap s line circle touch
  have g := contact lo ab hi s line circle touch
  exact h hk cap s g.line g.circle g.touch

#print axioms equation33_ae
#print axioms supported_contact
#print axioms contact
end
end Passive.Nodes
