import Passive.RemainingGain

/-! Different compatible states can have different unknown pixel responses.
Calibrate the two shapes on precisely the lags used by the scene. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Core Sensor Kernel MeasureTheory
variable {Θ : Type} {d : ℕ} {a b h r : ℝ}

def gain (P : States Θ) (θ : Θ) := (1+P.ℓ*P.η θ)/(1+P.η θ)

def image (μ : Measure ℝ) (P : States Θ) (θ : Θ) (m : ℤ) :=
  (power μ (m-1)+P.η θ*power μ (m+1)+P.q θ*interference μ m)/(1+P.η θ)

def balanced (P : States Θ) : States Θ := {P with ℓ := 1}

def jointC (μ : Θ → Measure ℝ) (P : States Θ) (n : ℕ) :=
  fun θ => camera (μ θ) P n θ

def Same (μ : Θ → Measure ℝ) (P : States Θ) (n : ℕ) :=
  ∀ θ ν (i : Fin (n+1)) (j : Fin n), let m : ℤ := i.val-j.val
    power (μ θ) m = power (μ ν) m ∧ image (μ θ) P θ m = image (μ ν) P ν m

variable {P : States Θ} {μ : Θ → Measure ℝ}

theorem gain_bounds {ν : Measure ℝ} (p : Physical ν P h) (θ : Θ) :
    0 < gain P θ ∧ gain P θ ≤ 1 := by
  have e := (sq_nonneg _).trans (p.states θ).1
  have a := mul_nonneg p.low e
  unfold gain
  refine ⟨div_pos (by linarith) (by linarith),?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1+P.η θ)]
  linarith [mul_le_mul_of_nonneg_right p.high e]

theorem response {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (p : Physical ν P h) (tiny : h ≤ cutoff (1/4-0)) (θ : Θ)
    (i : Fin (d+1)) (j : Fin d) (t : ℝ) :
    let m : ℤ := i.val-j.val
    (camera ν P d θ).op t (source j) i = image ν P θ m + gain P θ*t*power ν m := by
  intro m
  rw [physical_column p (a := 0) (b := 1/4) le_rfl le_rfl tiny]
  unfold image gain m
  ring

variable [∀ θ, IsProbabilityMeasure (μ θ)]

theorem same_pencil (p : ∀ θ, Physical (μ θ) P h) (tiny : h ≤ cutoff (1/4-0))
    (same : Same μ P d) (ν θ : Θ) (t : ℝ) :
    (jointC μ P d θ).op t = (camera (μ ν) (balanced P) d ν).op (gain P θ*t) := by
  have q : Physical (μ ν) (balanced P) h :=
    ⟨(p ν).support,zero_le_one,le_rfl,(p ν).states⟩
  have e := (sq_nonneg _).trans ((p ν).states ν).1
  have one : gain (balanced P) ν = 1 := by
    simp only [gain,balanced,one_mul]
    exact div_self (by linarith)
  apply equal_columns
  intro j
  ext i
  unfold jointC
  rw [response (p θ) tiny,response q tiny,one,one_mul,
    (same θ ν i j).1,(same θ ν i j).2]
  rfl

theorem two_shapes [Nonempty Θ] (p : ∀ θ, Physical (μ θ) P h)
    (tiny : h ≤ cutoff (1/4-0)) (same : Same μ P (d+2))
    (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1/4) :
    Can (Obs 0 (jointC μ P (d+2)) a b 0) r ↔
      PairTest (fun v => ∃ θ, v = gain P θ) a b 0 (2*r) := by
  let ν := Classical.arbitrary Θ
  have q : Physical (μ ν) (balanced P) h :=
    ⟨(p ν).support,zero_le_one,le_rfl,(p ν).states⟩
  obtain ⟨N,reg,_⟩ := integral_risk q (a := 0) (b := 1/4) le_rfl (by norm_num)
    le_rfl tiny d
  exact gain_exact (reg ν) (same_pencil p tiny same ν) (gain_bounds (p ν)) lo ab hi

#print axioms same_pencil
#print axioms two_shapes
end
end Passive.Aperture
