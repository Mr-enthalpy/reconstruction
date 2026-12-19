import Passive.SweepTransition

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc Cosine

def left : Param := ⟨-1,le_rfl,by norm_num⟩
def rightEnd : Param := ⟨1,by norm_num,le_rfl⟩

namespace Band
variable (E : Band)

def p : Field := E.markov.solution.choose

theorem stationary : Stationary angles E.K E.p := E.markov.solution.choose_spec.1
theorem unique (q : Field) (h : Stationary angles E.K q) : q = E.p :=
  E.markov.solution.choose_spec.2.2 q h
theorem bounded (v : Param × Phase) : 1/3 ≤ E.p v ∧ E.p v ≤ 5/3 :=
  E.markov.solution.choose_spec.2.1 v
theorem pos (v : Param × Phase) : 0 ≤ E.p v :=
  le_trans (by norm_num) (E.bounded v).1

def ratio (u : Param) := ∫ x, E.R (u,x)*E.p (u,x) ∂angles

theorem ratio_cont : Continuous E.ratio := by
  have r := E.cR
  apply cont angles (fun u x => E.R (u,x)*E.p (u,x))
  unfold Function.uncurry
  fun_prop

theorem start : E.ratio left = 1 := by
  have r (x : Phase) : E.R (left,x) = 1 := by
    change (1+E.t x)/√(distSq (E.t x) (-1)) = 1
    have p : 0 < 1+E.t x := by linarith [E.t_lo x]
    rw [show distSq (E.t x) (-1) = (1+E.t x)^2 by unfold distSq; ring,
      sqrt_sq p.le,div_self p.ne']
  unfold ratio
  simp_rw [r,one_mul]
  exact E.stationary.1 _

theorem pick {ρ : ℝ} (h : 1 ≤ ρ) :
    ∃ u : Param, E.ratio u ≤ ρ ∧ (E.ratio u = ρ ∨ u = rightEnd) := by
  letI : PreconnectedSpace (↥Param) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rcases le_total ρ (E.ratio rightEnd) with e|e
  · obtain ⟨u,g⟩ := intermediate_value_univ left rightEnd E.ratio_cont
      (show ρ ∈ Set.Icc (E.ratio left) (E.ratio rightEnd) from ⟨E.start.trans_le h,e⟩)
    exact ⟨u,g.le,Or.inl g⟩
  exact ⟨rightEnd,e,Or.inr rfl⟩

theorem mean : (∫ x, E.t x ∂angles) = (E.a+E.b)/2 := by
  have h : (∫ x, cos x.val ∂angles) = 0 := by simpa [wave] using wave_mean 1
  unfold t point
  rw [integral_add (integrable_const _) (int _ (by fun_prop)),integral_const_mul,h]
  simp

theorem endpoint (x : Phase) : E.R (rightEnd,x) = (1+E.t x)/(1-E.t x) := by
  change (1+E.t x)/√(distSq (E.t x) 1) = _
  rw [show distSq (E.t x) 1 = (1-E.t x)^2 by unfold distSq; ring,
    sqrt_sq (by linarith [E.t_hi x])]

theorem closing : 1 + (E.a+E.b)/3 ≤ E.ratio rightEnd ∧ E.ratio rightEnd ≤ 5/3 := by
  let f := fun x => E.p (rightEnd,x)
  have m : (∫ x, f x ∂angles) = 1 := E.stationary.1 _
  have i : Integrable f angles := int _ (by unfold f; fun_prop)
  have c := E.cR
  have j : Integrable (fun x => E.R (rightEnd,x)*f x) angles :=
    int _ (by unfold f; fun_prop)
  have e (x) : 1 + 2*E.t x ≤ E.R (rightEnd,x) ∧ E.R (rightEnd,x) ≤ 5/3 := by
    have p := E.t_hi x
    have d : 0 < 1-E.t x := by linarith
    rw [endpoint,le_div_iff₀ d,div_le_iff₀ d]
    constructor <;> nlinarith [sq_nonneg (E.t x)]
  constructor
  · have l (x) : f x + 2/3 * E.t x ≤ E.R (rightEnd,x) * f x := by
      have b : 1/3 ≤ f x := (E.bounded _).1
      nlinarith [mul_le_mul_of_nonneg_right (e x).1 (by linarith : 0 ≤ f x),E.t_lo x]
    have q := integral_mono (i.add ((int _ E.ct).const_mul (2/3:ℝ))) j l
    simp only [Pi.add_apply] at q
    rw [integral_add i ((int _ E.ct).const_mul _),m,integral_const_mul,mean] at q
    change _ ≤ ∫ x, E.R (rightEnd,x)*f x ∂angles
    linarith
  · have q := integral_mono j (i.const_mul (5/3:ℝ))
      (fun x => mul_le_mul_of_nonneg_right (e x).2 (E.pos (rightEnd,x)))
    rwa [integral_const_mul,m,mul_one] at q

#print axioms stationary
#print axioms unique
#print axioms pick
#print axioms closing
end Band
end
end Passive.Sweep
