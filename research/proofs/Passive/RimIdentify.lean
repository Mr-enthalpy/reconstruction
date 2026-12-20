import Passive.RimDeficit
import Passive.DiskEquation2
import Passive.DiskContinuity

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology Set Long Nodes Arc
variable {E : Band} {k m : ℕ}

theorem Match.identify_exponent (s : E.Match k m) (hk : 0 < k) (hm : 0 < m) :
    E.exponent s.arc = Q E.a E.b (1/((k+m:ℝ)/k)) := by
  have a : ∀ᵐ x ∂volume.restrict (Icc E.a E.b),
      E.candidate s (axis x) = (k:ℝ)*E.offset s.arc :=
    (ae_restrict_mem measurableSet_Icc).mono s.line
  have b : ∀ᵐ θ ∂volume, E.candidate s (unitCircle θ) ≤ s.level :=
    Eventually.of_forall fun θ => (s.contact hk hm
      (z := unitCircle θ) (by simp [unitCircle,Complex.norm_exp])).1
  have d : ∀ᵐ x ∂s.rest.pair, s.level ≤ E.candidate s (chart x) :=
    s.on_arc.mono fun x hx => ((s.contact hk hm (Nodes.on_circle x)).2 hx).ge
  have j := Nodes.identify E.lo E.ab E.hi hk (Nodes.contact E.lo E.ab E.hi s.laws a b d)
  rw [Match.level,mul_div_assoc,← Band.level,Nat.cast_add] at j
  have n : (k:ℝ) ≠ 0 := by positivity
  rw [exponent,one_div,inv_div]
  apply mul_left_cancel₀ n
  linarith

variable (E)

theorem endpoint_value : E.exponent rightEnd = limitValue E.a E.b := by
  obtain ⟨n,l⟩ := exists_nat_gt (max (E.ratio rightEnd) (onset E.a E.b))
  obtain ⟨s⟩ := E.match_exists (by decide : 0 < 1) (Nat.succ_pos n)
  have g := s.mass (by decide)
  have w := s.identify_exponent (by decide) (Nat.succ_pos n)
  norm_num at g w
  have a := (max_lt_iff.mp l).1
  have b := (max_lt_iff.mp l).2
  rw [min_eq_right (by linarith)] at g
  rw [← E.increasing.injective g,w,← one_div]
  exact (equation2_plateau E.lo E.ab E.hi (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (1:ℝ) ≤ 1+(n+1:ℝ))).1.mpr
    (by linarith)

theorem offset_value : E.offset rightEnd = -limitValue E.a E.b := by
  have g := E.endpoint_value
  rw [exponent,E.level_end] at g
  linarith

#print axioms Match.identify_exponent
#print axioms endpoint_value
end
end Passive.Sweep.Band
