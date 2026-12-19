import Passive.SweepAxis
import Passive.SweepChart

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Set Arc Nodes
variable {E : Band} {k m : ℕ}

theorem Match.mass (s : E.Match k m) (hk : 0 < k) :
    E.ratio s.arc = min ((k+m:ℝ)/k) (E.ratio rightEnd) := by
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  let y : Phase := ⟨0,le_rfl,pi_pos.le⟩
  have h : s.arc.val ≤ cos y.val := by simpa [y] using s.arc.property.2
  have e := s.balance y
  rw [E.saturated s.arc y h] at e
  by_cases l : s.arc = rightEnd
  · rw [← l]
    symm
    apply min_eq_right
    rw [le_div_iff₀ K]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (s.rest.pos y)]
  have b : E.ratio s.arc = (k+m:ℝ)/k := by
    rw [s.support y l h] at e
    rw [eq_div_iff K.ne']
    linarith
  rw [← b,min_eq_left (E.increasing.monotone (show s.arc ≤ rightEnd from s.arc.property.2))]

theorem Match.determined (s t : E.Match k m) (hk : 0 < k) (hm : 0 < m) :
    s.arc = t.arc ∧ s.rest.val = t.rest.val := by
  have e := E.increasing.injective ((s.mass hk).trans (t.mass hk).symm)
  refine ⟨e,funext fun y => ?_⟩
  have a := s.balance y
  rw [e] at a
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)
    (add_right_cancel (a.trans (t.balance y).symm))

theorem projected (E : Band) (u : Param) (S : Set ℝ) (h : MeasurableSet S) :
    (E.ξ u).real {z | -z.re ∈ S} = ∫ y in proj ⁻¹' S, E.q u y ∂angles := by
  have e : MeasurableSet {z : ℂ | -z.re ∈ S} :=
    (show Measurable (fun z : ℂ => -z.re) by fun_prop) h
  rw [ξ,Profile.mapped _ lift_cont.measurable e]
  have j : liftCircle ⁻¹' {z | -z.re ∈ S} = proj ⁻¹' S := by
    ext y
    simp [proj,mem_preimage,liftCircle,phase,Complex.exp_ofReal_mul_I_re]
  rw [j]
  rfl

theorem Match.laws (s : E.Match k m) :
    Swept E.a E.b k m (E.μ s.arc) s.rest.pair (E.ξ s.arc) (branch E.a E.b) := by
  refine ⟨E.on_circle _,(E.on_circle _).mono (fun _ hz => branch_sq E.lo E.ab E.hi hz),
    E.swept _,?_⟩
  intro S h
  have i := (int (σ := angles) _ s.rest.cont).integrableOn (s := proj ⁻¹' S)
  have j := (int (σ := angles) _ (E.q_cont s.arc)).integrableOn (s := proj ⁻¹' S)
  rw [s.rest.project S h,E.projected _ S h,← uniform S h,← integral_const_mul,
    ← integral_const_mul,← integral_add (i.const_mul _) (j.const_mul _)]
  simp_rw [s.balance]
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem laws_exist (E : Band) (hk : 0 < k) (hm : 0 < m) :
    ∃ s : E.Match k m, Swept E.a E.b k m (E.μ s.arc) s.rest.pair
      (E.ξ s.arc) (branch E.a E.b) := by
  obtain ⟨s⟩ := E.match_exists hk hm
  exact ⟨s,s.laws⟩

#print axioms Match.determined
#print axioms Match.laws
#print axioms laws_exist
end
end Passive.Sweep.Band
