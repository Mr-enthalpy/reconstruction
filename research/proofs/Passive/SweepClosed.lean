import Passive.SweepTotal

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Nodes Arc Set
variable {E : Band} {k m : ℕ}

def Match.level (s : E.Match k m) :=
  k * (∫ w, E.total s.arc (-1) w ∂angles) / 2

theorem Match.contact (s : E.Match k m) (hk : 0 < k) (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    E.candidate s z ≤ s.level ∧ (-z.re ≤ s.arc.val → E.candidate s z = s.level) := by
  obtain ⟨l,h⟩ := coordinate_range hz
  have c := E.total_order (s.arc_open hk hm) l h
  have e := s.total_eq hm hz
  unfold level
  constructor
  · have b := integral_mono (E.total_int s.arc l h) (E.total_int s.arc le_rfl (by norm_num))
      (fun w => (c w).1)
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)]
  · intro hx
    rw [funext (fun w => (c w).2 hx)] at e
    linarith

theorem positive_mass (E : Band) {L : ℝ} (hL : 1 ≤ L) :
    ∃ p : ℕ, ∀ {k m : ℕ} (s : E.Match k m),
      0 < k → 0 < m → (k:ℝ)+m ≤ L*k →
      let R := exp (-(k:ℝ)*Long.Q E.a E.b ((k:ℝ)/(k+m:ℕ)))
      let P := ((k:ℝ)+1)^p
      let n := k+1+m
      R/P ≤ best (Icc E.a E.b) k n ∧
      best (Icc E.a E.b) k n ≤ fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ∧
      fixed (Icc E.a E.b) n (mid (E.μ s.arc) k) ≤ P*R := by
  obtain ⟨p,h⟩ := E.circle_suffices hL
  refine ⟨p,?_⟩
  intro k m s hk hm cap
  apply h s (B := s.level) hk cap
  · exact Filter.Eventually.of_forall fun θ => (s.contact hk hm
      (z := unitCircle θ) (by simp [unitCircle,Complex.norm_exp])).1
  exact fun z hz hx => ((s.contact hk hm hz).2 hx).ge

#print axioms Match.contact
#print axioms positive_mass
end
end Passive.Sweep.Band
