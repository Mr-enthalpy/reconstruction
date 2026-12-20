import Passive.Toeplitz.ToeplitzArc
import Passive.Toeplitz.ToeplitzEnds

namespace Passive.Toeplitz
noncomputable section
open Real Arc
variable {a : ℂ → ℂ} {α B A : ℝ}

def circle := {z : ℂ | ‖z‖ = 1}

def HasAngle (a : ℂ → ℂ) (B : ℝ) :=
  ∃ f : ℂ → ℝ, ContinuousOn f circle ∧
    (∀ z : ℂ, ‖z‖ = 1 → |f z| ≤ B) ∧ ∀ z : ℂ, ‖z‖ = 1 → a z = (‖a z‖:ℂ)*cis (f z)

def phaseRate (B A α : ℝ) := 2*B*(1+16*A/α)

theorem HasAngle.symbol (angle : HasAngle a B)
    (bp : 1 ≤ B) (ap : 0 ≤ A) (p : 0 < α)
    (lower : ∀ z, ‖z‖ = 1 → α ≤ ‖a z‖) (s : Slope a A) :
    Symbol a α B (phaseRate B A α) := by
  obtain ⟨f,c,b,e⟩ := angle
  have local_bound (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (l : |f u-f v| ≤ 1/2) :
      α*|f u-f v| ≤ 4*A*‖u-v‖ := by
    have j := mul_le_mul_of_nonneg_right (lower _ hu) (abs_nonneg (f u-f v))
    have k := mul_le_mul_of_nonneg_left (cis_lower l) (norm_nonneg (a u))
    linarith [angular_gap (e u hu) (e v hv),s u v hu hv]
  refine ⟨lower,f,⟨c.comp_continuous (show Continuous unitCircle by unfold unitCircle;fun_prop)
    (fun t => unit_norm t),b,?_⟩,e⟩
  intro u v hu hv
  have bound : |f u-f v| ≤ 2*B := by
    linarith [abs_sub (f u) (f v),b u hu,b v hv]
  have r : 0 ≤ 16*A/α := by positivity
  have easy (h : 1 ≤ (1+16*A/α)*‖u-v‖) : |f u-f v| ≤ phaseRate B A α*‖u-v‖ := by
    rw [phaseRate,mul_assoc]
    exact bound.trans (le_mul_of_one_le_right (by linarith) h)
  by_cases large : 1 ≤ ‖u-v‖
  · exact easy (one_le_mul_of_one_le_of_one_le (by linarith) large)
  by_cases short : |f u-f v| ≤ 1/2
  · have i : |f u-f v| ≤ (16*A/α)*‖u-v‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ p]
      linarith [local_bound u v hu hv short,mul_nonneg ap (norm_nonneg (u-v))]
    apply i.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by linarith) (by linarith))
  obtain ⟨z,o,cont,h⟩ := short_arc hu hv (not_le.mp large)
  have path : ContinuousOn (fun s => |f u-f (arc u v s)|) (Set.Icc 0 1) :=
    (continuousOn_const.sub (c.comp cont (fun t ht => (h t ht).1))).abs
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one path (show (1:ℝ)/2 ∈ _ from
    ⟨by simp [z],by rw [o];exact (not_le.mp short).le⟩)
  change |f u-f (arc u v t)| = 1/2 at eq
  have j := local_bound u _ hu (h t ht).1 eq.le
  rw [eq] at j
  apply easy
  rw [add_mul,one_mul]
  apply le_add_of_nonneg_of_le (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left (h t ht).2 ap]

#print axioms HasAngle.symbol
end
end Passive.Toeplitz
