import Passive.SweepLine

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Nodes Arc Set
variable {E : Band} {k m : ℕ}

theorem Match.cancel (s : E.Match k m) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1/4) :
    k * (∫ y, E.q s.arc y * cross t y ∂angles) + m * logPot s.rest.pair chart (axis t) = 0 := by
  have c := cross_cont ht hi
  have q := E.q_cont s.arc
  have d := s.rest.cont
  rw [chart_line,← integral_const_mul,← integral_const_mul,
    ← integral_add (int _ (by fun_prop)) (int _ (by fun_prop))]
  have e (y : Phase) : k * (E.q s.arc y * cross t y) + m * (s.rest.val y * cross t y) =
      ((k:ℝ)+m)*cross t y := by
    rw [← mul_assoc,← mul_assoc,← add_mul,add_comm ((k:ℝ)*_),s.balance]
  simp_rw [e]
  rw [integral_const_mul,cross_zero ht hi,mul_zero]

theorem Match.line (s : E.Match k m) (t : ℝ) (ht : t ∈ Icc E.a E.b) :
    E.candidate s (axis t) = (k:ℝ)*E.offset s.arc := by
  have e : ∃ x, t = point E.a E.b x := by
    let c := (2*t-E.a-E.b)/(E.b-E.a)
    have p := sub_pos.mpr E.ab
    have l : -1 ≤ c := (le_div_iff₀ p).mpr (by linarith [ht.1])
    have h : c ≤ 1 := (div_le_iff₀ p).mpr (by linarith [ht.2])
    refine ⟨arccos c,?_⟩
    rw [point,cos_arccos l h]
    unfold c
    field_simp
    ring
  obtain ⟨x,rfl⟩ := e
  rw [candidate,actual,E.line_potential,mul_add,add_right_comm,
    s.cancel (E.lo.trans ht.1) (ht.2.trans E.hi),zero_add]

theorem circle_suffices (E : Band) {L : ℝ} (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ {k m : ℕ} (s : E.Match k m) {B : ℝ},
      0 < k → (k:ℝ)+m ≤ L*k →
      (∀ᵐ θ ∂volume, E.candidate s (unitCircle θ) ≤ B) →
      (∀ z : ℂ, ‖z‖ = 1 → -z.re ≤ s.arc.val → B ≤ E.candidate s z) →
      let R := exp (-(k:ℝ)*Long.Q E.a E.b ((k:ℝ)/(k+m:ℕ)))
      let P := ((k:ℝ)+1)^p
      let n := k+1+m
      R/P ≤ best (Icc E.a E.b) k n ∧
      best (Icc E.a E.b) k n ≤ fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ∧
      fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ≤ P*R := by
  obtain ⟨p,h⟩ := E.estimate hL
  refine ⟨p,?_⟩
  intro k m s B hk cap circle touch
  exact h s hk cap ((ae_restrict_mem measurableSet_Icc).mono s.line) circle touch

#print axioms Match.line
#print axioms circle_suffices
end
end Passive.Sweep.Band
