import Passive.OvalProject

namespace Passive.Ellipse.Segment
noncomputable section
open MeasureTheory Charge
variable {e t B : ℝ} (I : Segment e)

theorem far_cap (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ Real.exp (-(n:ℝ)) ≤ 1/4 := by
  have k := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,h,d⟩ := ((Filter.eventually_ge_atTop m).and
    (k.eventually_lt_const (by norm_num : (0:ℝ) < 1/4))).exists
  exact ⟨n,h,d.le⟩

theorem floor (l : 0 ≤ t) (u : t ≤ 1) :
    t^2*infimum I.oval ≤ ovalF I.a I.b e t := by
  obtain ⟨p,U,V,W,j,h⟩ := oval_masses I.low.left I.ab (by linarith [I.high.right]) I.low.lo
    (by linarith [I.low.hi]) l u
  let μ := I.innerLaw p.1
  have a (n : ℕ) : I.raw μ n ≤ U := by
    rw [show μ = I.innerLaw p.1 from rfl,← I.inner_part]
    exact (h n).1
  have b : I.coupling μ p.2 ≤ V := by
    obtain ⟨n,_,k⟩ := far_cap 0
    rw [show μ = I.innerLaw p.1 from rfl,← I.cross_part _ _ k]
    exact (h n).2.1
  have c (n : ℕ) : exterior e p.2 n ≤ W := by
    rw [← outer_part p.2 n]
    exact (h n).2.2
  have g : Ellipse.feasible I.oval (U + I.correction μ) :=
    ⟨μ,inferInstance,(I.split_iff μ _).mpr fun n => add_le_add (a n) le_rfl⟩
  have d := I.energy_floor μ p.2 t c
  have m := mul_le_mul_of_nonneg_left (Ellipse.lower _ g) (sq_nonneg t)
  have v := mul_le_mul_of_nonneg_left b
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) l) (sub_nonneg.mpr u))
  rw [← j,mix]
  linarith

theorem attain_bound (l : 0 ≤ t) (u : t ≤ 1/2) (g : Ellipse.feasible I.oval B) :
    ovalF I.a I.b e t ≤ t^2*B := by
  obtain ⟨μ,p,h⟩ := g
  obtain ⟨ρ,rfl⟩ := I.lift_law μ
  obtain ⟨W,c,d⟩ := I.energy_match (I.innerLaw ρ) l u
  let ν : ProbabilityMeasure Angle := ⟨(I.balance (I.innerLaw ρ) l u).law,inferInstance⟩
  change t^2*I.correction (I.innerLaw ρ) =
    2*t*(1-t)*I.coupling (I.innerLaw ρ) ν+(1-t)^2*W at d
  apply optimal
  refine ⟨(ρ,ν),fun n => ?_⟩
  obtain ⟨m,k,j⟩ := far_cap n
  apply (cost_mono _ _ l (by linarith) (ρ,ν) k).trans
  change mix t (part _ _ m (ρ,ρ)) (part _ _ m (ρ,ν)) (part _ _ m (ν,ν)) ≤ _
  rw [I.inner_part,I.cross_part _ _ j,outer_part,mix]
  have a := mul_le_mul_of_nonneg_left ((I.split_iff (I.innerLaw ρ) B).mp h m) (sq_nonneg t)
  have b : exterior e ν m ≤ W := c m
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (1-t))]

theorem plateau (l : 0 ≤ t) (u : t ≤ 1/2) :
    ovalF I.a I.b e t = t^2*infimum I.oval := by
  refine le_antisymm ?_ (I.floor l (by linarith))
  obtain ⟨B,b⟩ := I.trial
  rcases l.eq_or_lt with h|p
  · subst t
    simpa using I.attain_bound (t := 0) le_rfl (by norm_num) b
  have m := pow_pos p 2
  rw [mul_comm,← div_le_iff₀ m]
  apply le_csInf (s := {x | Ellipse.feasible I.oval x}) ⟨B,b⟩
  intro x hx
  rw [div_le_iff₀ m,mul_comm]
  exact I.attain_bound l u hx

#print axioms floor
#print axioms attain_bound
#print axioms plateau
end
end Passive.Ellipse.Segment
