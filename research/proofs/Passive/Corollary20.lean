import Passive.PhaseRapidity

/-! Equation (51), including the rectangular aperture and uniformity in phase. -/
namespace Passive.Aperture
noncomputable section
open Real MeasureTheory Coherent Ellipse
variable {p b ε : ℝ}

def rectangle (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2*p)⁻¹ • volume.restrict (Set.Ioc (-p) p)

theorem rectangle_law (hp : 0 < p) : IsProbabilityMeasure (rectangle p) := by
  constructor
  rw [rectangle,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,Real.volume_Ioc,sub_neg_eq_add,← two_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*p)⁻¹),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem rectangle_moments (hp : 0 < p) :
    mean (rectangle p) = 0 ∧ second (rectangle p) = p^2/3 := by
  have h : -p ≤ p := by linarith
  constructor
  · rw [mean,rectangle,integral_smul_measure,← intervalIntegral.integral_of_le h,integral_id,
      neg_sq,sub_self,zero_div,smul_zero]
  · rw [second,rectangle,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
      ← intervalIntegral.integral_of_le h,integral_pow,smul_eq_mul]
    norm_num
    field_simp
    ring

theorem rectangle_supported (hu : p ≤ 1/4) : Supported (rectangle p) p := by
  refine ⟨?_,hu⟩
  unfold rectangle
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
  exact abs_le.mpr ⟨h.1.le,h.2⟩

def rectangleCurve (p η l φ : ℝ) (w : ℂ) :=
  (w+η/w+↑(√η*cos φ)*quotient (rectangle p) w)/(1+(l:ℂ)*η)

theorem equation51 (hb : 0 < b) (hu : b ≤ 1/4) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ p η l φ : ℝ, 0 < p → p < u → 0 ≤ η → η < u →
    l ∈ Set.Icc (0:ℝ) 1 → ∀ D : DiskChart, -↑b ∈ D.U →
    (∀ z ∈ frontier D.U, ∃ w : ℂ, ‖w‖ = 1 ∧ rectangleCurve p η l φ w = z) →
    let q := √η*cos φ
    |rapidity ‖D.ψ (-↑b)‖ - rapidity b -
      b/(1-b^2)*((l-b^2)*η + (-seriesJ (-b))*q*p^2/3)| ≤ ε*(η+|q| *p^2/3) := by
  obtain ⟨r,rp,v⟩ := Centered.expansion hb hu he
  refine ⟨min (1/4) (r/2),by positivity,?_⟩
  intro p η l φ hp a e s f D b0 rim q
  obtain ⟨pa,pr⟩ := lt_min_iff.mp a
  obtain ⟨ea,er⟩ := lt_min_iff.mp s
  let A : Centered := ⟨rectangle p,rectangle_law hp,p,rectangle_supported pa.le,
    (rectangle_moments hp).1,η,q,l,e,f⟩
  have eq : A.t = q*(p^2/3) := congrArg (q * ·) (rectangle_moments hp).2
  have sc : A.scale = η+|q| *p^2/3 := by
    rw [Centered.scale,eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p^2/3)]
    change η + _ = _
    ring
  have z : |q| ≤ 1 := by
    unfold q
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg η)]
    exact mul_le_one₀ (Real.sqrt_le_one.mpr (by linarith)) (abs_nonneg _) (abs_cos_le_one _)
  have sm : A.scale < r := by
    rw [sc]
    nlinarith [mul_le_mul_of_nonneg_right z (sq_nonneg p)]
  have u := v A D ⟨b0,rim⟩ (show p < r by linarith) sm
  rw [sc,Centered.first,eq] at u
  dsimp only [A] at u
  convert u using 2
  ring_nf

#print axioms rectangle_moments
#print axioms equation51
end
end Passive.Aperture
