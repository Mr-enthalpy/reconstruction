import Passive.OpticalBounds

/-! The normalized pencil and its physical columns, including the coherent term. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {h : ℝ}
  {d n : ℕ}
variable {Θ : Type} {a b z : ℝ}

structure States (Θ : Type) where
  η : Θ → ℝ
  q : Θ → ℝ
  ℓ : ℝ

variable (μ : Measure ℝ) (P : States Θ)

def A (θ : Θ) := Coherent.alpha (mean μ) (P.η θ) (P.q θ)
def V (θ : Θ) := Coherent.phase (mean μ) (P.q θ)
def B (θ : Θ) := P.ℓ*A μ P θ - (1-P.ℓ)*mean μ*V μ P θ
def H (θ : Θ) := second μ*V μ P θ

def camera (d : ℕ) (θ : Θ) : Camera d (d+1) :=
  ⟨(1+A μ P θ)⁻¹ • (band μ d (-1)+A μ P θ • band μ d 1+
      H μ P θ • crop d (d+1) (cross μ)),
    (1+A μ P θ)⁻¹ • (band μ d 0+B μ P θ • band μ d 0)⟩

def sheet (d : ℕ) (a b : ℝ) : Sheet Θ d (d+1) a b where
  α := A μ P
  q := V μ P
  l := P.ℓ
  κ := (1-P.ℓ)*mean μ
  r := second μ
  S t := band μ d (-1) + t.val • band μ d 0
  U _ := band μ d 1
  V t := t.val • band μ d 0
  W _ := crop d (d+1) (cross μ)

def distance (θ ν : Θ) := Coherent.size (A μ P θ-A μ P ν) (B μ P θ-B μ P ν) (H μ P θ-H μ P ν)

theorem distance_eq (a b : ℝ) (d : ℕ) : (sheet μ P d a b).distance = distance μ P := by
  funext θ ν
  simp only [Sheet.distance,sheet,distance,B,H]
  congr 1 <;> ring

variable {μ P}

theorem numerator (θ : Θ) (d : ℕ) (t : ℝ) (x : Space d)
    (hp : 0 < 1+A μ P θ) :
    (1+A μ P θ) • (camera μ P d θ).op t x =
      (band μ d (-1)+t • band μ d 0) x + A μ P θ • band μ d 1 x +
      B μ P θ • (t • band μ d 0) x + H μ P θ • crop d (d+1) (cross μ) x := by
  simp only [camera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply]
  rw [smul_add (1+A μ P θ),smul_inv_smul₀ hp.ne',smul_comm (1+A μ P θ) t,
    smul_inv_smul₀ hp.ne',smul_add t,smul_comm t (B μ P θ)]
  abel

/-- Integral of (36) on an actual scene basis vector. 'interference'
already includes the factor two in the real cross term. -/
theorem equation36 [IsProbabilityMeasure μ] (p : Supported μ h) (θ : Θ) (small : P.η θ ≤ 1/64)
    (phase : P.q θ ^ 2 ≤ P.η θ) (i : Fin (d+1)) (j : Fin d) (t : ℝ) :
    let m : ℤ := i.val-j.val
    (camera μ P d θ).op t (source j) i =
      (power μ (m-1) + P.η θ * power μ (m+1) + (1+P.ℓ*P.η θ)*t*power μ m +
        P.q θ * interference μ m)/(1+P.η θ) := by
  intro m
  have pos := Coherent.positive ((mean_le p).trans (by linarith [p.small] : h ≤ 1)) small phase
  have eq : 2*(interference μ m/2) = mean μ*(power μ (m-1)-power μ (m+1))+
      second μ*cross μ m := by linarith [exact_cross p m]
  have alg := Coherent.equation38 pos ((sq_nonneg _).trans phase) eq P.ℓ t (G := power μ m)
  obtain ⟨e,f⟩ := Coherent.plane pos P.ℓ (P.η θ) (second μ)
  rw [e,f,show 2*P.q θ*(interference μ m/2)=P.q θ*interference μ m by ring] at alg
  rw [alg]
  simp only [camera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,band,crop_shift,zero_add]
  change (1+A μ P θ)⁻¹*(power μ (-1+m)+A μ P θ*power μ (1+m)+H μ P θ*cross μ m)+
    t*((1+A μ P θ)⁻¹*(power μ m+B μ P θ*power μ m)) = _
  rw [show -1+m=m-1 by ring,add_comm (1:ℤ) m]
  unfold B H A V
  ring

#print axioms equation36
end
end Passive.Aperture
