import Passive.SweepArc

namespace Passive.Sweep
noncomputable section
open Real Arc Set MeasureTheory
variable {c u : ℝ}

theorem transported (hc : 0 ≤ c) (cu : c < 1) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0:ℝ)..π, g (cos x) * edge (2*c^2-1) (cos x)) =
    ∫ x in (0:ℝ)..π, g (point (-1) (2*c^2-1) x) *
      (2*c^2-1-point (-1) (2*c^2-1) x) := by
  let f := fun x => g (cos x) * edge (2*c^2-1) (cos x)
  have q : Continuous f := by unfold f edge; fun_prop
  have p : Continuous (jac c) := by
    unfold jac
    fun_prop (disch := intro x; exact (jac_pos hc cu x).ne')
  have a := intervalIntegral.integral_comp_mul_deriv (f := bend c)
    (a := 0) (b := π) (fun x _ => bend_deriv hc cu x) p.continuousOn q
  have v : bend c π = π := by
    rw [bend,cos_pi_div_two,mul_zero,arccos_zero]
    ring
  rw [v] at a
  have z : (∫ x in (0:ℝ)..bend c 0, f x) = 0 := by
    have e : bend c 0 = 2*arccos c := by simp [bend]
    have l : 0 ≤ bend c 0 := by rw [e]; linarith [arccos_nonneg c]
    have h : bend c 0 ≤ π := by rw [e]; linarith [arccos_le_pi_div_two.mpr hc]
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le l]
    intro x hx
    have m := cos_le_cos_of_nonneg_of_le_pi hx.1 h hx.2
    rw [bend_cos hc cu,point,cos_zero] at m
    simp [f,edge,max_eq_right (by linarith : 2*c^2-1-cos x ≤ 0)]
  change (∫ x in (0:ℝ)..π, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (q.intervalIntegrable (0:ℝ) (bend c 0)) (q.intervalIntegrable _ π),z,zero_add,← a]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro x hx
  simp only [Function.comp_apply,f,mul_assoc,jac_edge hc cu hx]
  rw [bend_cos hc cu]

theorem transport (lu : -1 ≤ u) (hu : u ≤ 1) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (cos x.val)*edge u (cos x.val) ∂angles) =
    ∫ x, g (point (-1) u x.val)*(u-point (-1) u x.val) ∂angles := by
  rw [angle_integral (fun x => g (cos x)*edge u (cos x)),
    angle_integral (fun x => g (point (-1) u x)*(u-point (-1) u x)),law_avg,law_avg]
  rcases hu.eq_or_lt with e|h
  · subst u
    have v (x : ℝ) : edge 1 (cos x) = 1-cos x := by
      have p := sub_nonneg.mpr (cos_le_one x)
      rw [edge,max_eq_left p,← sq,sqrt_sq p]
    have w (x : ℝ) : point (-1) 1 x = cos x := by unfold point; ring
    simp_rw [v,w]
  let c := √((1+u)/2)
  have cp : 0 ≤ c := sqrt_nonneg _
  have cu : c < 1 := (sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by linarith)
  have e : 2*c^2-1 = u := by unfold c; rw [sq_sqrt (by linarith)]; ring
  have m := transported cp cu g hg
  rw [e] at m
  exact congrArg (fun r => r/π) m

#print axioms transport
end
end Passive.Sweep
