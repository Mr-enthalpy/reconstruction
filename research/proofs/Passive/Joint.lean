import Passive.Distortion

namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε Δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ} {N : Ratios a b → Space n}

def Hard (o : Fin d) (C : Θ → Camera d n) (a b τ : ℝ) (dist : Θ → Θ → ℝ) :=
  ∀ μ ν, ∃ (t s : Ratios a b) (x w : Space d), Valid o x ∧ Valid o w ∧
    (C μ).op t x = (C ν).op s w ∧ τ*dist μ ν ≤ |t.val-s.val|

def Diameter (dist : Θ → Θ → ℝ) (Δ : ℝ) :=
  (∀ μ ν, dist μ ν ≤ Δ) ∧ ∀ c, (∀ μ ν, dist μ ν ≤ c) → Δ ≤ c

theorem calibration_lower {dist : Θ → Θ → ℝ}
    (tight : Diameter dist Δ) (hard : Hard o C a b τ dist) (ht : 0 < τ)
    (hε : 0 ≤ ε) {r : ℝ} (hr : r ∈ radii o C a b ε k) : τ*Δ ≤ 2*r := by
  obtain ⟨_,A,ach⟩ := hr
  rw [mul_comm,← le_div_iff₀ ht]
  apply tight.2
  intro μ ν
  obtain ⟨t,s,x,w,hx,hw,eq,g⟩ := hard μ ν
  have e := (compressed_iff RealWindow.complete_real _ _ _).mp ach _ _ _ _
    (exact_obs hε t.property hx μ) (exact_obs hε s.property hw ν) (congrArg (read A) eq)
  rw [le_div_iff₀ ht,mul_comm]
  exact g.trans (abs_le.mpr ⟨by linarith [e.2],e.1⟩)

theorem joint_upper (reg : Regular o (C θ) N τ L)
    (near : Near C θ a b L Δ) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    τ*risk o C a b ε k ≤ 4*L*(width k (curve N)+ε+Δ) := by
  have ht := reg.scale
  have hl := reg.pos
  let J := risk o C a b ε k
  have u : τ*J - 4*L*(ε+Δ) ≤ 4*L*width k (curve N) := by
    apply fit_inf (by positivity)
    rintro r ⟨hr,S,good⟩
    let A := (coords n).symm.toLinearMap.comp S
    have approx (t : Ratios a b) : ∃ v, ‖N t - A v‖ ≤ r := by
      obtain ⟨v,hv⟩ := good t
      refine ⟨v,?_⟩
      unfold curve at hv
      rw [norm_coords,reg.unit,mul_one] at hv
      rw [← norm_coords,map_sub]
      change len (coords n (N t)-coords n ((coords n).symm (S v))) ≤ r
      rw [LinearEquiv.apply_symm_apply]
      exact hv
    have bnd : J ≤ 4*L*(r+ε+Δ)/τ :=
      risk_le ⟨by positivity,A,fixed_upper reg near hε hΔ hr approx⟩
    linarith [(le_div_iff₀ ht).mp bnd]
  unfold J at u
  linarith

/-- Saturation at the length of the prior interval. The two metrics
enter separately as an operator deviation and an exact same-image test. -/
theorem joint {dist : Θ → Θ → ℝ} (reg : Regular o (C θ) N τ L)
    (near : Near C θ a b L Δ) (tight : Diameter dist Δ)
    (hard : Hard o C a b τ dist) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) (short : b-a ≤ 1) :
    let S := min (b-a) (width k (curve N)+ε+Δ)
    let J := risk o C a b ε k
    τ*S/6 ≤ J ∧ J ≤ 4*L*S/τ := by
  have ht := reg.scale
  have hl := reg.pos
  constructor
  · apply le_csInf (show (radii o C a b ε k).Nonempty from ⟨_,prior reg.interval.le⟩)
    intro r hr
    have w := width_lower reg hε hr
    have c := calibration_lower tight hard ht hε hr
    obtain ⟨r0,A,ach⟩ := hr
    have e := noise_lower reg hε ach
    rcases le_total ε 1 with h|h
    · rw [min_eq_right h] at e
      linarith [mul_le_mul_of_nonneg_left (min_le_right (b-a) (width k (curve N)+ε+Δ)) ht.le]
    · rw [min_eq_left h] at e
      linarith [mul_le_mul_of_nonneg_left
        ((min_le_left (b-a) (width k (curve N)+ε+Δ)).trans short) ht.le]
  · rw [le_div_iff₀ ht,mul_comm]
    rcases le_total (b-a) (width k (curve N)+ε+Δ) with h|h
    · rw [min_eq_left h]
      have bnd : risk o C a b ε k ≤ (b-a)/2 := risk_le (prior reg.interval.le)
      have u : τ ≤ 4*L := by linarith [reg.large,reg.room]
      linarith [mul_le_mul_of_nonneg_left bnd ht.le,
        mul_le_mul_of_nonneg_right u (sub_nonneg.mpr reg.interval.le),
        mul_pos ht (sub_pos.mpr reg.interval)]
    · rw [min_eq_right h]
      exact joint_upper reg near hε hΔ

theorem fixed (K : Camera d n) (reg : Regular o K N τ L) (hε : 0 ≤ ε)
    (short : b-a ≤ 1) :
    let S := min (b-a) (width k (curve N)+ε)
    let J := risk o (fun _ : Unit => K) a b ε k
    τ*S/6 ≤ J ∧ J ≤ 4*L*S/τ := by
  have near : Near (fun _ : Unit => K) () a b L 0 := by
    intro _ t x
    simp
  have tight : Diameter (fun _ _ : Unit => (0:ℝ)) 0 :=
    ⟨fun _ _ => le_rfl,fun _ h => h () ()⟩
  have hard : Hard o (fun _ : Unit => K) a b τ (fun _ _ => 0) := by
    intro _ _
    let s : Ratios a b := ⟨a,le_rfl,reg.interval.le⟩
    exact ⟨s,s,_,_,source_valid o,source_valid o,rfl,by simp⟩
  simpa only [add_zero] using (joint (k := k) reg near tight hard hε le_rfl short)

#print axioms calibration_lower
#print axioms joint_upper
#print axioms joint
#print axioms fixed
end
end Passive.Sensor
