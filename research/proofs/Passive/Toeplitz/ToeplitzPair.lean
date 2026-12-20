import Passive.Toeplitz.ToeplitzGauge

namespace Passive.Toeplitz
noncomputable section
open Real Arc
open scoped ComplexConjugate

/-- The angle hypotheses specify zero winding of g and of w⁻¹ f.
The gauge level condition uses F = f/g, not the separate magnitudes. -/
structure Pair where
  G : Gauge
  f : ℂ → ℂ
  g : ℂ → ℂ
  F : ℂ → ℂ
  pf : Regular f
  pg : Regular g
  cf : ContinuousOn F circle
  ratio : ∀ w, ‖w‖ = 1 → f w = F w*g w
  rim : ∀ w, ‖w‖ = 1 → G.ρ (F w) = 1
  β : ℝ
  Q : ℝ
  b : ℝ
  bp : 1 ≤ b
  pos : 0 < β
  qp : 0 < Q
  floor : ∀ w, ‖w‖ = 1 → β ≤ ‖g w‖
  mf : ∀ w, ‖w‖ = 1 → ‖f w‖ ≤ Q
  mg : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ Q
  sf : Slope f Q
  sg : Slope g Q
  af : HasAngle (down f) b
  ag : HasAngle g b

namespace Pair
variable (S : Pair) {z w : ℂ} {τ : ℝ}

def B := S.b+2*π
def M := S.Q+2*S.G.R*S.Q
def A := 2*S.M
def gap (τ : ℝ) := τ/S.G.P*S.β

theorem bp' : 1 ≤ S.B := by unfold B;linarith [S.bp,pi_pos]
theorem mq : S.Q ≤ S.M := le_add_of_nonneg_right (by have := S.qp;have := S.G.rp;positivity)
theorem mp : 0 < S.M := S.qp.trans_le S.mq
theorem ap : 0 < S.A := mul_pos (by norm_num) S.mp
theorem gap_pos (h : 0 < τ) : 0 < S.gap τ := mul_pos (div_pos h S.G.pp) S.pos

theorem ne (h : ‖w‖ = 1) : S.F w ≠ 0 := by
  intro e
  have k := S.rim w h
  rw [e,S.G.zero] at k
  exact zero_ne_one k

theorem inner_angle (h : S.G.ρ z < 1) :
    HasAngle (down (mix S.f S.g z)) S.B := by
  have t : HasAngle (fun w => 1-z/S.F w) π :=
    HasAngle.principal (continuousOn_const.sub (continuousOn_const.div S.cf
      (fun w hw => S.ne hw))) (fun w hw => S.G.slit (h.trans_eq (S.rim w hw).symm))
  refine S.af.product t (fun w hw => ?_) (by unfold B;linarith [pi_pos])
  unfold down mix
  rw [S.ratio w hw]
  have u := S.ne hw
  field_simp

theorem outer_angle (h : 1 < S.G.ρ z) :
    HasAngle (mix S.f S.g z) S.B := by
  have nz : z ≠ 0 := by rintro rfl;rw [S.G.zero] at h;linarith
  have t : HasAngle (fun w => 1-S.F w/z) π :=
    HasAngle.principal (continuousOn_const.sub (S.cf.div continuousOn_const
      (fun _ _ => nz))) (fun w hw => S.G.slit ((S.rim w hw).trans_lt h))
  have v : HasAngle (fun w => S.F w-z) (2*π) := by
    refine (HasAngle.fixed (-z)).product t (fun w _ => ?_) (by linarith)
    field_simp
    ring
  refine S.ag.product v (fun w hw => ?_) le_rfl
  rw [mix,S.ratio w hw];ring

theorem sep (h : τ ≤ |1-S.G.ρ z|) (hw : ‖w‖ = 1) :
    S.gap τ ≤ ‖mix S.f S.g z w‖ := by
  have u := S.G.lip (S.F w) z
  rw [S.rim w hw] at u
  have v : τ/S.G.P ≤ ‖S.F w-z‖ := by
    rw [div_le_iff₀ S.G.pp,mul_comm]
    exact h.trans u
  rw [mix,S.ratio w hw,← sub_mul,norm_mul]
  exact mul_le_mul v (S.floor w hw) S.pos.le (norm_nonneg _)

#print axioms inner_angle
#print axioms outer_angle
#print axioms sep
end Pair
end
end Passive.Toeplitz
