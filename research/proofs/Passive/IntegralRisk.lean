import Passive.PhysicalSize

/-! The continuous pixel version of (39). All smallness thresholds depend only on the prior interval. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}
open Leak
variable {P : States Θ}

def tau (w : ℝ) := w/1024
def radius (w : ℝ) := min (w/4) (1/(128*invBound (tau w) 16))
def cutoff (w : ℝ) := min (w/600000000) (radius w/(6144*invBound (tau w) 16))

theorem constants {w : ℝ} (hw : 0 < w) :
    0 < tau w ∧ 0 < invBound (tau w) 16 ∧ 0 < radius w ∧ 0 < cutoff w := by
  unfold cutoff radius invBound tau
  refine ⟨by positivity,by positivity,lt_min (by positivity) (by positivity),?_⟩
  apply lt_min (by positivity)
  exact div_pos (lt_min (by positivity) (by positivity)) (by positivity)

theorem local_bounds {w δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1/4) (tiny : h ≤ cutoff w)
    (hd : δ ≤ 12*h) :
    let M := invBound (tau w) 16
    let R := radius w
    2*R ≤ w ∧ R ≤ 1/8 ∧ M*(16*(8*δ)+2*R*16) ≤ 1/2 ∧ M*(16*(8*δ)*2) ≤ R/2 := by
  intro M R
  have hm : 0 < M := (constants hw).2.1
  have r : R ≤ w/4 := min_le_left _ _
  have q : R ≤ 1/(128*M) := min_le_right _ _
  have e := (le_div_iff₀ (by positivity : 0 < 128*M)).mp q
  have f : h ≤ R/(6144*M) := tiny.trans (min_le_right _ _)
  have g := (le_div_iff₀ (by positivity : 0 < 6144*M)).mp f
  have d := mul_le_mul_of_nonneg_left hd hm.le
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem integral_risk [Nonempty Θ] (p : Physical μ P h) (lo : 0 ≤ a) (ab : a < b)
    (hi : b ≤ 1/4) (tiny : h ≤ cutoff (b-a)) (d : ℕ) :
    ∃ N : Θ → Ratios a b → Space (d+3),
      (∀ θ, Regular 0 (camera μ P (d+2) θ) (N θ) (tau (b-a)) 16) ∧
      ∀ (θ : Θ) (k : ℕ) (ε : ℝ), 0 ≤ ε →
        let S := min 1 (width k (curve (N θ))+ε+diameter μ P)
        let J := risk 0 (camera μ P (d+2)) a b ε k
        tau (b-a)*(b-a)*S/98308 ≤ J ∧ J ≤ 32*16*S/tau (b-a) := by
  have w := sub_pos.mpr ab
  have bound : h ≤ (b-a)/600000000 := tiny.trans (min_le_left _ _)
  have t : 216*h ≤ 1 := by linarith
  have s := p.small t
  have hn := (abs_nonneg _).trans (mean_le s.support)
  have dp := s.tight
  have dt : Diameter (sheet μ P (d+2) a b).distance (diameter μ P) := by
    rw [distance_eq]
    exact dp.1
  obtain ⟨ts,_,rp,_⟩ := constants w
  obtain ⟨r₁,r₂,contract,start⟩ := local_bounds w (by linarith) tiny
    (show diameter μ P ≤ 12*h by linarith [dp.2])
  obtain ⟨hp,per⟩ := p.perturbation t
  have pe : perturbation μ (6*h) ≤ 1/100 := by linarith
  have ed (θ : Θ) :
      Cap ((camera μ P (d+2) θ).slope-(idealCamera (d+2)).slope) (1/100) := by
    intro x
    apply ((s.parts θ (d+2)).2 x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold perturbation at pe
    linarith
  have cu (u : Ratios a b) : Cap ((sheet μ P (d+2) a b).U u-idealBand (d+2) 1) (216*h) :=
    fun x => (band_error s.support (d+2) 1 x).trans
      (mul_le_mul_of_nonneg_right s.weighted (norm_nonneg x))
  exact shift_risk (s.rep lo hi (d+2)) dt lo hi (profile_columns d)
    hp (by positivity : 0 ≤ 216*h) pe
    (fun θ u => s.op θ _ (lo.trans u.property.1) (u.property.2.trans hi))
    ed cu (fun u => s.middle d (lo.trans u.property.1) (u.property.2.trans hi))
    (fun _ => cross_norm s.support _ _) (by linarith) ts (by norm_num)
    (by unfold tau;linarith) (by unfold tau;linarith) rp.le r₁ r₂ contract start

/-- The same hypotheses suffice for the physical column identity. -/
theorem physical_column (p : Physical μ P h) (lo : 0 ≤ a) (hi : b ≤ 1/4)
    (tiny : h ≤ cutoff (b-a)) (θ : Θ) (i : Fin (d+1)) (j : Fin d) (t : ℝ) :
    let m : ℤ := i.val-j.val
    (camera μ P d θ).op t (source j) i =
      (power μ (m-1)+P.η θ*power μ (m+1)+(1+P.ℓ*P.η θ)*t*power μ m+
        P.q θ*interference μ m)/(1+P.η θ) := by
  have bound : h ≤ (b-a)/600000000 := tiny.trans (min_le_left _ _)
  exact equation36 ⟨p.support,by linarith⟩ θ
    (by linarith [(p.states θ).2]) (p.states θ).1 i j t

#print axioms constants
#print axioms integral_risk
#print axioms physical_column
end
end Passive.Aperture
