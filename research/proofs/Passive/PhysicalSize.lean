import Passive.ApertureCaps

/-! Convert a box on the physical parameters to uniform bounds. The diameter itself keeps all correlations. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

variable {P : States Θ}

structure Physical (μ : Measure ℝ) (P : States Θ) (h : ℝ) : Prop where
  support : ∀ᵐ u ∂μ, |u| ≤ h
  low : 0 ≤ P.ℓ
  high : P.ℓ ≤ 1
  states : ∀ θ, P.q θ ^ 2 ≤ P.η θ ∧ P.η θ ≤ h

theorem Physical.small (p : Physical μ P h) (tiny : 216*h ≤ 1) : Small μ P h (6*h) := by
  have su : Supported μ h := ⟨p.support,by linarith⟩
  have hm := mean_le su
  have hn := (abs_nonneg _).trans hm
  refine ⟨su,tiny,by positivity,by linarith,fun θ => ?_⟩
  obtain ⟨phase,cap⟩ := p.states θ
  have hp := (sq_nonneg _).trans phase
  have q : |P.q θ| ≤ 1 := by nlinarith [sq_abs (P.q θ)]
  have sq : |mean μ*P.q θ| ≤ h := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) q).trans hm
  have den : 1/2 ≤ 1+mean μ*P.q θ := by linarith [(abs_le.mp sq).1]
  have pos : 0 < 1+mean μ*P.q θ := by linarith
  have v : |V μ P θ| ≤ 2 := by
    rw [V,Coherent.phase,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    linarith
  have aa : |A μ P θ| ≤ 4*h := by
    rw [A,Coherent.alpha,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    have b := abs_sub (P.η θ) (mean μ*P.q θ)
    rw [abs_of_nonneg hp] at b
    linarith [mul_le_mul_of_nonneg_left den hn]
  have bb : |B μ P θ| ≤ 6*h := by
    unfold B
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg p.low,abs_of_nonneg (sub_nonneg.mpr p.high)]
    have j := (mul_le_of_le_one_left (abs_nonneg _) p.high).trans aa
    have k := (mul_le_of_le_one_left (abs_nonneg _) (by linarith [p.low] : 1-P.ℓ ≤ 1)).trans hm
    linarith [mul_le_mul k v (abs_nonneg _) hn]
  obtain ⟨r₁,r₂⟩ := moment_bounds su
  refine ⟨by linarith,bb,?_⟩
  rw [H,abs_mul,abs_of_nonneg r₁]
  nlinarith [mul_le_mul_of_nonneg_left v r₁]

theorem Physical.perturbation (p : Physical μ P h) (tiny : 216*h ≤ 1) :
    0 ≤ Aperture.perturbation μ (6*h) ∧ Aperture.perturbation μ (6*h) ≤ 984*h := by
  have su := (p.small tiny).support
  have hp := (abs_nonneg _).trans (mean_le su)
  obtain ⟨r₁,r₂⟩ := moment_bounds su
  unfold Aperture.perturbation
  constructor <;> nlinarith

def diameter (μ : Measure ℝ) (P : States Θ) :=
  sSup {r | ∃ θ ν, r = distance μ P θ ν}

omit [IsProbabilityMeasure μ] in
theorem Small.tight [Nonempty Θ] (s : Small μ P h z) :
    Diameter (distance μ P) (diameter μ P) ∧ diameter μ P ≤ 2*z := by
  have bd (θ ν : Θ) : distance μ P θ ν ≤ 2*z := by
    obtain ⟨a,b,c⟩ := s.limits θ
    obtain ⟨a',b',c'⟩ := s.limits ν
    exact max_le (by linarith [abs_sub (A μ P θ) (A μ P ν)])
      (max_le (by linarith [abs_sub (B μ P θ) (B μ P ν)])
        (by linarith [abs_sub (H μ P θ) (H μ P ν)]))
  have ex := Classical.arbitrary Θ
  have least (r : ℝ) (u : ∀ θ ν, distance μ P θ ν ≤ r) : diameter μ P ≤ r := by
    apply csSup_le (show {r | ∃ θ ν, r = distance μ P θ ν}.Nonempty from ⟨_,ex,ex,rfl⟩)
    rintro _ ⟨θ,ν,rfl⟩
    exact u θ ν
  refine ⟨⟨fun θ ν => ?_,least⟩,least _ bd⟩
  apply le_csSup _ (show distance μ P θ ν ∈ {r | ∃ θ ν, r = distance μ P θ ν}
    from ⟨θ,ν,rfl⟩)
  refine ⟨2*z,?_⟩
  rintro _ ⟨θ,ν,rfl⟩
  exact bd θ ν

#print axioms Small.tight
#print axioms Physical.small
end
end Passive.Aperture
