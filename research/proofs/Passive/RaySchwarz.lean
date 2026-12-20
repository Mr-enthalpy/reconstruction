import Passive.RayBlaschke
import Passive.RayNodes

namespace Passive.Ray
noncomputable section
open Metric Finset Real
variable {f : ℂ → ℂ} {M u : ℝ} {k : ℕ}
abbrev disk := ball (0:ℂ) 1

theorem on_circle (u : ℝ) {z : ℂ} (h : ‖z‖ = 1) : ‖1-u*z‖ = ‖z-u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq (z-u),Complex.normSq_sub,Complex.normSq_sub,
    Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq z,h]
  simp [Complex.mul_re]
  ring

theorem remove_zero (hu : |u| < 1) (hd : DifferentiableOn ℂ f disk)
    (bound : ∀ z ∈ disk, ‖f z‖ ≤ M) (zero : f u = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ (∀ z ∈ disk, ‖g z‖ ≤ M) ∧
      ∀ z ∈ disk, f z = factor u z*g z := by
  let g (z : ℂ) := (1-u*z)*dslope f u z
  have p : (u:ℂ) ∈ disk := by simpa [disk] using hu
  have d : DifferentiableOn ℂ g disk :=
    (show Differentiable ℂ (fun z : ℂ => 1-u*z) by fun_prop).differentiableOn.mul
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds p)).mpr hd)
  have e (z : ℂ) : (z-u)*g z = (1-u*z)*f z := by
    have a := sub_smul_dslope f u z
    rw [zero,sub_zero,smul_eq_mul] at a
    unfold g
    rw [mul_left_comm,a]
  refine ⟨g,d,?_,?_⟩
  · let V := ball (-(u:ℂ)) 1
    have v (z : ℂ) : z ∈ V ↔ z+u ∈ disk := by
      simp [V,disk,dist_eq_norm,sub_neg_eq_add]
    have a : DifferentiableOn ℂ (fun z : ℂ => g (z+u)) V :=
      d.comp (differentiableOn_id.add_const _) (fun z h => (v z).mp h)
    intro z hz
    have l : z-u ∈ V := (v _).mpr (by simpa using hz)
    have c : (0:ℂ) ∈ V := (v _).mpr (by simpa using p)
    have t : ‖g (z-u+u)‖ ≤ M := by
      refine Aperture.weighted_maximum isOpen_ball isBounded_ball a
        (m := fun w : ℂ => ‖1-u*(w+u)‖*M) (by fun_prop) ?_ ?_ c l
      · intro w hw
        have o := e (w+u)
        rw [add_sub_cancel_right] at o
        rw [← norm_mul,o,norm_mul]
        exact mul_le_mul_of_nonneg_left (bound _ ((v w).mp hw)) (norm_nonneg _)
      · intro w hw
        have o := frontier_ball_subset_sphere hw
        rw [mem_sphere,dist_eq_norm,sub_neg_eq_add] at o
        dsimp only
        rw [on_circle u o,add_sub_cancel_right]
    simpa using t
  · intro z hz
    have a : ‖z‖ < 1 := by simpa [disk] using hz
    have b := norm_pos_iff.mp ((norm_nonneg _).trans_lt (smaller hu a))
    rw [factor,div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ b]

theorem zeros (S : Finset (Fin k)) (y : Fin k → ℝ) (hy : Function.Injective y)
    (small : ∀ i, |y i| < 1) (hd : DifferentiableOn ℂ f disk)
    (bound : ∀ z ∈ disk, ‖f z‖ ≤ M) (zero : ∀ i ∈ S, f (y i) = 0)
    {x : ℝ} (hx : |x| < 1) :
    ‖f x‖ ≤ (∏ i ∈ S, rho x (y i))*M := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using bound x (by simpa [disk] using hx)
  | @insert i S hi ih =>
    obtain ⟨g,d,b,e⟩ := remove_zero (small i) hd bound (zero i (mem_insert_self i S))
    have a (j : Fin k) (h : j ∈ S) : g (y j) = 0 := by
      have v := zero j (mem_insert_of_mem h)
      have p : (y j:ℂ) ∈ disk := by simpa [disk] using small j
      have t : ‖(y j:ℂ)‖ < 1 := by simpa using small j
      rw [e _ p] at v
      have l : (y j:ℂ) ≠ y i := fun a => hi ((hy (Complex.ofReal_injective a)) ▸ h)
      exact (mul_eq_zero.mp v).resolve_left
        (div_ne_zero (sub_ne_zero.mpr l) (norm_pos_iff.mp
          ((norm_nonneg _).trans_lt (smaller (small i) t))))
    have r : ‖factor (y i) x‖ = rho x (y i) := by
      rw [rho,← Real.norm_eq_abs,← Complex.norm_real]
      simp [factor]
    rw [e _ (by simpa [disk] using hx : (x:ℂ) ∈ disk),norm_mul,r,prod_insert hi,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih d b a) (rho_nn _ _)

#print axioms zeros
end
end Passive.Ray
