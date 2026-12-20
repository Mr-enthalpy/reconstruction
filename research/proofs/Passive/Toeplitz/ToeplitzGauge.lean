import Passive.Toeplitz.ToeplitzAngle
import Passive.Toeplitz.ToeplitzPencil
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Passive.Toeplitz
noncomputable section
open Real Arc
open scoped ComplexConjugate

/-- Unit sublevel set of the radial function, without convexity. -/
structure Gauge where
  ρ : ℂ → ℝ
  P : ℝ
  R : ℝ
  pp : 0 < P
  rp : 0 < R
  lip : ∀ u v, |ρ u-ρ v| ≤ P*‖u-v‖
  bound : ∀ u, ‖u‖ ≤ R*ρ u
  scale : ∀ (t : ℝ), 0 ≤ t → ∀ z, ρ ((t:ℂ)*z) = t*ρ z

namespace Gauge
variable (G : Gauge)

theorem zero : G.ρ 0 = 0 := by simpa using G.scale 0 le_rfl 0

theorem nn (z : ℂ) : 0 ≤ G.ρ z :=
  nonneg_of_mul_nonneg_right ((norm_nonneg z).trans (G.bound z)) G.rp

theorem cont : Continuous G.ρ := by
  apply LipschitzWith.continuous (K := ⟨G.P,G.pp.le⟩)
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq,dist_eq_norm]
  exact G.lip u v

theorem slit {z w : ℂ} (h : G.ρ z < G.ρ w) : 1-z/w ∈ Complex.slitPlane := by
  have nz : w ≠ 0 := by
    rintro rfl
    rw [G.zero] at h
    exact (G.nn z).not_gt h
  rw [Complex.mem_slitPlane_iff]
  by_contra! u
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
    zero_sub,neg_eq_zero] at u
  have p : 1 ≤ (z/w).re := by linarith [u.1]
  have e : ((z/w).re:ℂ) = z/w := by apply Complex.ext <;> simp [u.2]
  have b := G.scale (z/w).re (by linarith) w
  rw [e,div_mul_cancel₀ _ nz] at b
  exact h.not_ge (b.symm ▸ le_mul_of_one_le_left (G.nn w) p)

end Gauge

variable {a b c : ℂ → ℂ} {A B C : ℝ}

theorem HasAngle.product (ha : HasAngle a A) (hb : HasAngle b B)
    (m : ∀ z : ℂ, ‖z‖ = 1 → c z = a z*b z) (l : A+B ≤ C) : HasAngle c C := by
  obtain ⟨f,h,u,e⟩ := ha
  obtain ⟨g,k,v,r⟩ := hb
  refine ⟨fun z => f z+g z,h.add k,fun z hz => ?_,fun z hz => ?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (u z hz) (v z hz)).trans l)
  rw [m z hz,norm_mul,Complex.ofReal_mul,cis_add]
  conv_lhs => rw [e z hz,r z hz]
  ring

theorem HasAngle.principal (h : ContinuousOn a circle) (p : Set.MapsTo a circle Complex.slitPlane) :
    HasAngle a π :=
  ⟨fun z => (a z).arg,Complex.continuousOn_arg.comp h p,fun _ _ => Complex.abs_arg_le_pi _,
    fun _ _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩

theorem HasAngle.fixed (z : ℂ) : HasAngle (fun _ => z) π :=
  ⟨fun _ => z.arg,continuousOn_const,fun _ _ => Complex.abs_arg_le_pi _,
    fun _ _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩

#print axioms Gauge.slit
#print axioms HasAngle.product
end
end Passive.Toeplitz
