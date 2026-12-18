import Passive.ApertureModel

/-! A single perturbation estimate works for the numerator and for the slope. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

variable {P : States Θ}

structure Small (μ : Measure ℝ) (P : States Θ) (h z : ℝ) : Prop where
  support : Supported μ h
  radius : 216*h ≤ 1
  pos : 0 ≤ z
  tiny : z ≤ 1/2
  limits : ∀ θ, |A μ P θ| ≤ z ∧ |B μ P θ| ≤ z ∧ |H μ P θ| ≤ z

theorem Small.weighted (s : Small μ P h z) : 48*second μ ≤ 216*h := by
  have hp := (abs_nonneg _).trans (mean_le s.support)
  nlinarith [(moment_bounds s.support).2,s.radius]

omit [IsProbabilityMeasure μ] in
theorem Small.scale (s : Small μ P h z) (θ : Θ) :
    1/2 ≤ 1+A μ P θ ∧ 1+A μ P θ ≤ 2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (s.limits θ).1
  constructor <;> linarith [s.tiny]

theorem Small.band (s : Small μ P h z) (d : ℕ) (k : ℤ) :
    Cap (Aperture.band μ d k) 16 := by
  have ideal : Cap (idealBand d k) 6 := by
    have b : Budget (fun j => spike (k+j)) (1*6) := by
      apply major k zero_le_one
      intro i
      by_cases e : k+i = 0
      · simp [spike,weight,e]
      rw [spike,if_neg e,abs_zero,one_mul]
      exact (weight_pos _).le
    simpa [idealBand] using b.bound d (d+1)
  intro x
  have e := band_error s.support d k x
  rw [LinearMap.sub_apply] at e
  linarith [ideal x,norm_le_norm_sub_add (Aperture.band μ d k x) (idealBand d k x),
    mul_le_mul_of_nonneg_right (s.weighted.trans s.radius) (norm_nonneg x),norm_nonneg x]

theorem Small.cross (s : Small μ P h z) (d n : ℕ) :
    Cap (crop d n (Aperture.cross μ)) 16 := by
  intro x
  have e := cross_norm s.support d n x
  rw [LinearMap.sub_apply] at e
  linarith [ideal_norm d n x,norm_le_norm_sub_add (crop d n (Aperture.cross μ) x)
    (crop d n profile x),mul_le_mul_of_nonneg_right s.radius (norm_nonneg x),norm_nonneg x]

theorem Small.rep (s : Small μ P h z) (lo : 0 ≤ a) (hi : b ≤ 1/4) (d : ℕ) :
    Represents (sheet μ P d a b) (camera μ P d) 16 := by
  refine ⟨s.scale,fun t => ⟨s.band d 1,?_,s.cross _ _⟩,
    fun θ u x => numerator θ d u x (by linarith [(s.scale θ).1])⟩
  intro x
  change ‖(t.val • Aperture.band μ d 0) x‖ ≤ _
  rw [LinearMap.smul_apply,norm_smul_of_nonneg (lo.trans t.property.1)]
  have bnd : t.val ≤ 1 := by linarith [t.property.2]
  exact (mul_le_of_le_one_left (norm_nonneg _) bnd).trans (s.band _ _ _)

omit [IsProbabilityMeasure μ] in
theorem scaled {S F U W : Space d →ₗ[ℝ] Space n} {α β γ r : ℝ}
    (f : Cap F 1) (e : Cap (S-F) r) (u : Cap U 16) (w : Cap W 16)
    (p : 1/2 ≤ 1+α) (aa : |α| ≤ z) (bb : |β| ≤ z) (cc : |γ| ≤ z) :
    Cap ((1+α)⁻¹ • (S+β • U+γ • W)-F) (2*(r+33*z)) := by
  intro x
  have hz := (abs_nonneg _).trans aa
  have hp : 0 < 1+α := by linarith
  have eq : (1+α) • (((1+α)⁻¹ • (S+β • U+γ • W)-F) x) =
      ((S-F) x+β • U x)+γ • W x-α • F x := by
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
    rw [smul_sub,smul_inv_smul₀ hp.ne',add_smul,one_smul]
    abel
  let v := ((1+α)⁻¹ • (S+β • U+γ • W)-F) x
  have q := congrArg norm eq
  rw [norm_smul_of_nonneg hp.le] at q
  have vb : ‖β • U x‖ ≤ z*(16*‖x‖) := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul bb (u x) (norm_nonneg _) hz
  have vc : ‖γ • W x‖ ≤ z*(16*‖x‖) := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul cc (w x) (norm_nonneg _) hz
  have va : ‖α • F x‖ ≤ z*(1*‖x‖) := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul aa (f x) (norm_nonneg _) hz
  linarith [mul_le_mul_of_nonneg_right p (norm_nonneg v),e x,norm_add_le ((S-F) x) (β • U x),
    norm_add_le ((S-F) x+β • U x) (γ • W x),
    norm_sub_le ((S-F) x+β • U x+γ • W x) (α • F x)]

def perturbation (μ : Measure ℝ) (z : ℝ) := 4*(48*second μ+33*z)

theorem Small.parts (s : Small μ P h z) (θ : Θ) (d : ℕ) :
    let C := camera μ P d θ
    let K := idealCamera d
    let v := 2*(48*second μ+33*z)
    Cap (C.base-K.base) v ∧ Cap (C.slope-K.slope) v := by
  obtain ⟨aa,bb,cc⟩ := s.limits θ
  have base := band_error s.support d (-1)
  have slope := band_error s.support d 0
  rw [main_shift] at base
  rw [direct_shift] at slope
  have f : Cap (idealCamera d).base 1 := fun x => by
    rw [one_mul]; exact (embed_norm (Fin.succ_injective d) x).le
  have g : Cap (idealCamera d).slope 1 := fun x => by
    rw [one_mul]; exact (embed_norm (Fin.castSucc_injective d) x).le
  refine ⟨scaled f base (s.band d 1) (s.cross d _) (s.scale θ).1 aa aa cc,?_⟩
  have m := scaled g slope (s.band d 0) (s.band d 0) (s.scale θ).1 aa bb
    (show |(0:ℝ)| ≤ z by simpa using s.pos)
  rw [zero_smul,add_zero] at m
  exact m

theorem Small.op (s : Small μ P h z) (θ : Θ) (d : ℕ) {t : ℝ} (lo : 0 ≤ t)
    (hi : t ≤ 1/4) : Cap ((camera μ P d θ).op t-(idealCamera d).op t)
      (perturbation μ z) := by
  intro x
  obtain ⟨f,g⟩ := s.parts θ d
  let C := camera μ P d θ
  let K := idealCamera d
  have eq : (C.op t-K.op t) x = (C.base-K.base) x+t • (C.slope-K.slope) x := by
    simp only [Pencil.op,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_sub]
    abel
  apply le_trans (le_of_eq (congrArg norm eq))
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg lo]
  have p := mul_le_of_le_one_left (norm_nonneg ((C.slope-K.slope) x))
    (show t ≤ 1 by linarith)
  unfold perturbation
  linarith [f x,g x]

theorem Small.middle (s : Small μ P h z) (d : ℕ) {t : ℝ} (lo : 0 ≤ t)
    (hi : t ≤ 1/4) :
    Cap (t • Aperture.band μ (d+2) 0-Sensor.middle d t) (216*h) := by
  have e := band_error s.support (d+2) 0
  rw [direct_shift] at e
  intro x
  rw [Sensor.middle,← smul_sub,LinearMap.smul_apply,norm_smul_of_nonneg lo]
  exact (mul_le_of_le_one_left (norm_nonneg _) (show t ≤ 1 by linarith)).trans
    ((e x).trans (mul_le_mul_of_nonneg_right s.weighted (norm_nonneg x)))

#print axioms Small.op
#print axioms scaled
#print axioms Small.rep
end
end Passive.Aperture
