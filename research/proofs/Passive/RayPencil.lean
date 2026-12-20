import Passive.RayMaximum
import Passive.RayKernel

/-! Relative, rather than absolute, information about a nearly cancelling family
of left normals. Only finite-pencil estimates enter the argument. -/
namespace Passive.Ray
noncomputable section
open Finset Real
variable {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure Pencil (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  F : X →ₗ[ℂ] Y
  G : X →ₗ[ℂ] Y
  e : Y

namespace Pencil
variable (P : Pencil X Y) (a c : Fin n → ℂ) (v : Fin n → Y →ₗ[ℂ] ℂ)

def normal := ∀ i, v i P.e = 1 ∧ ∀ x, v i (P.F x) = a i*v i (P.G x)

def inner (C : ℝ) (z : ℂ) := ∀ y, ∃ (b : ℂ) (x : X),
  y = b • P.e + (P.F x - z • P.G x) ∧ ‖b‖ ≤ C*‖y‖ ∧ ‖P.G x‖ ≤ C*‖y‖

def outer (C E : ℝ) (z : ℂ) := ∃ x, ‖P.G x‖ ≤ C ∧ ‖P.e + (P.F x - z • P.G x)‖ ≤ E

def combination (y : Y) := ∑ i, c i*v i y
def response (z : ℂ) (y : Y) := kernel a (fun i => c i*v i y) z

variable {P a c v} {z : ℂ} {C E L M : ℝ}

theorem resolvent (nv : P.normal a v) (hz : ∀ i, z ≠ a i) (c : Fin n → ℂ)
    (b : ℂ) (x : X) :
    response a c v z (b • P.e + (P.F x - z • P.G x)) =
    b*kernel a c z - combination c v (P.G x) := by
  unfold response kernel combination
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  dsimp only
  rw [map_add,map_sub,map_smul,map_smul,(nv i).1,(nv i).2,smul_eq_mul,smul_eq_mul]
  have k := sub_ne_zero.mpr (hz i)
  field_simp
  ring

theorem propagate {U : Set ℂ} (ho : IsOpen U) (inside : ∀ i, a i ∈ U)
    (nv : P.normal a v) (cp : 0 ≤ C) (mp : 0 ≤ M) (lp : 0 ≤ L)
    (solve : ∀ z ∈ frontier U, P.inner C z)
    (r : ∀ y, ‖combination c v y‖ ≤ L*‖y‖)
    (bound : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M)
    (hz : z ∉ U) (y : Y) :
    ‖response a c v z y‖ ≤ C*(M+L)*‖y‖ := by
  apply exterior ho inside (by positivity) _ hz
  intro w hw
  have j (i : Fin n) : w ≠ a i := fun e => hw.2
    (by rw [ho.interior_eq,e];exact inside i)
  obtain ⟨b,x,eq,p,q⟩ := solve w hw y
  change ‖response a c v w y‖ ≤ _
  calc
    _ = ‖b*kernel a c w - combination c v (P.G x)‖ := by
      conv_lhs => rw [eq,resolvent nv j]
    _ ≤ _ := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      linarith [mul_le_mul p (bound w hw) (norm_nonneg _) (by positivity),
        (r _).trans (mul_le_mul_of_nonneg_left q lp)]

theorem estimate {U : Set ℂ} (ho : IsOpen U) (inside : ∀ i, a i ∈ U)
    (nv : P.normal a v) (cp : 0 ≤ C) (mp : 0 ≤ M) (lp : 0 ≤ L)
    (solve : ∀ z ∈ frontier U, P.inner C z)
    (r : ∀ y, ‖combination c v y‖ ≤ L*‖y‖)
    (bound : ∀ z ∈ frontier U, ‖kernel a c z‖ ≤ M)
    (hz : z ∉ U) (out : P.outer C E z) :
    ‖kernel a c z‖ ≤ C*(M+L)*E + L*C := by
  obtain ⟨x,h,k⟩ := out
  have j (i : Fin n) : z ≠ a i := fun e => hz (e.symm ▸ inside i)
  have b := propagate ho inside nv cp mp lp solve r bound hz
    ((1:ℂ) • P.e + (P.F x - z • P.G x))
  rw [resolvent nv j,one_mul,one_smul] at b
  have m := b.trans (mul_le_mul_of_nonneg_left k (by positivity))
  linarith [norm_sub_norm_le (kernel a c z) (combination c v (P.G x)),
    (r _).trans (mul_le_mul_of_nonneg_left h lp)]

#print axioms estimate
end Pencil
end
end Passive.Ray
