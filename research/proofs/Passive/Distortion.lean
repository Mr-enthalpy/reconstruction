import Passive.Experiment

namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r e Δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ} {N : Ratios a b → Space n}
  {A : V k →ₗ[ℝ] Space n}

theorem forced_fit (reg : Regular o (C θ) N τ L) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (ach : Can (Read (read A) (Obs o C a b ε)) r)
    (t : Ratios a b) : ∃ v, ‖N t - A v‖ ≤ 2*r/τ := by
  apply (residual A _ (div_nonneg (by linarith) reg.scale.le)).mpr
  intro p hp
  by_cases h : p = 0
  · simp [h]
  have pos := norm_pos_iff.mpr h
  have m : ‖‖p‖⁻¹ • p‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  have g := hidden_lower reg hε ach t _ (by simp [hp]) m
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr pos),← mul_assoc,
    mul_comm τ, mul_assoc,← div_eq_inv_mul,div_le_iff₀ pos] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ reg.scale]
  linarith

theorem width_lower (reg : Regular o (C θ) N τ L) (hε : 0 ≤ ε)
    (hr : r ∈ radii o C a b ε k) : τ*width k (curve N) ≤ 2*r := by
  obtain ⟨r0,A,ach⟩ := hr
  rw [mul_comm,← le_div_iff₀ reg.scale]
  apply below
  refine ⟨div_nonneg (by linarith) reg.scale.le,(coords n).toLinearMap.comp A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := forced_fit reg hε r0 ach t
  refine ⟨v,?_⟩
  change len (coords n (N t) - coords n (A v)) ≤ 2*r/τ * len (coords n (N t))
  rw [← map_sub,norm_coords,norm_coords,reg.unit,mul_one]
  exact hv

def Near (C : Θ → Camera d n) (θ : Θ) (a b L Δ : ℝ) :=
  ∀ φ (t : Ratios a b), Cap ((C φ).op t - (C θ).op t) (L*Δ)

theorem nominal (near : Near C θ a b L Δ) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    {y : Space n} {t : ℝ} (obs : Obs o C a b ε y t) :
    ∃ x, Valid o x ∧ ‖y - (C θ).op t x‖ ≤ ε + 2*L*Δ := by
  obtain ⟨ht,φ,x,hx,h⟩ := obs
  have g := near φ ⟨t,ht⟩ x
  change ‖(C φ).op t x - (C θ).op t x‖ ≤ L*Δ*‖x‖ at g
  refine ⟨x,hx,(norm_sub_le_norm_sub_add_norm_sub y ((C φ).op t x) _).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg hL hΔ)]

theorem fixed_upper (reg : Regular o (C θ) N τ L) (near : Near C θ a b L Δ)
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) (he : 0 ≤ e)
    (good : ∀ t, ∃ v, ‖N t-A v‖ ≤ e) :
    Can (Read (read A) (Obs o C a b ε)) (4*L*(e+ε+Δ)/τ) := by
  rw [compressed_iff RealWindow.complete_real]
  intro y z t s p q same
  have hL := reg.pos.le
  let u : Ratios a b := ⟨s,q.1⟩
  let v : Ratios a b := ⟨t,p.1⟩
  let K := C θ
  let E := ε + 2*L*Δ
  obtain ⟨x,hx,g⟩ := nominal near hL hΔ p
  obtain ⟨w,hw,f⟩ := nominal near hL hΔ q
  have est (i : Ratios a b) (a : Space d) (b : Space n)
      (ha : Valid o a) (hb : ‖b - K.op i a‖ ≤ E) :
      ‖b‖ ≤ E + L*2 ∧ |inner ℝ (N u) b-inner ℝ (N u) (K.op i a)| ≤ E := by
    constructor
    · exact (norm_le_norm_sub_add b (K.op i a)).trans (add_le_add hb
        ((reg.gain _ _).trans (mul_le_mul_of_nonneg_left ha.2.2 hL)))
    · rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [reg.unit,one_mul]; exact hb)
  obtain ⟨a1,b1⟩ := est v x y hx g
  obtain ⟨a2,b2⟩ := est u w z hw f
  have hz : read A (y-z) = 0 := by rw [map_sub,same,sub_self]
  have hidden : |inner ℝ (N u) (y-z)| ≤ min e 1 * ‖y-z‖ := by
    rcases le_total e 1 with h|h
    · rw [min_eq_left h]; exact (residual A _ he).mp (good u) _ hz
    · rw [min_eq_right h]; simpa only [reg.unit] using abs_real_inner_le_norm (N u) (y-z)
  have er : 0 ≤ E := by unfold E; positivity
  have h1 := mul_le_mul_of_nonneg_left
    ((norm_sub_le y z).trans (add_le_add a1 a2)) (le_min he zero_le_one)
  have upper : |inner ℝ (N u) y-inner ℝ (N u) z| ≤ 2*E + 4*L*e := by
    rw [← inner_sub_right]
    apply hidden.trans
    linarith [mul_le_mul_of_nonneg_left (min_le_left e 1) hL,
      mul_le_mul_of_nonneg_left (min_le_right e 1) er]
  have hz0 : inner ℝ (N u) (K.op u w) = 0 := reg.normal u w
  have eq : inner ℝ (N u) (K.op v x) = (t-s)*inner ℝ (N u) (K.slope x) := by
    have a := shift K s (t-s) x
    rw [add_sub_cancel] at a
    change inner ℝ (N u) (K.op t x) = _
    rw [a,inner_add_right,real_inner_smul_right,show inner ℝ (N u) (K.op s x) = 0
      from reg.normal u x,zero_add]
  rw [hz0] at b2
  have main : |inner ℝ (N u) (K.op v x)| ≤ 4*E+4*L*e := by
    obtain ⟨c1,c2⟩ := abs_le.mp b1
    obtain ⟨d1,d2⟩ := abs_le.mp b2
    obtain ⟨f1,f2⟩ := abs_le.mp upper
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [eq,abs_mul] at main
  have r := (mul_le_mul_of_nonneg_left (reg.transverse u x hx)
    (abs_nonneg (t-s))).trans main
  have bnd : |t-s| ≤ 2*(4*L*(e+ε+Δ)/τ) := by
    rw [← mul_div_assoc,le_div_iff₀ reg.scale]
    unfold E at r
    linarith [mul_le_mul_of_nonneg_right reg.large hε,mul_nonneg hL he]
  exact ⟨(abs_le.mp bnd).2,by linarith [(abs_le.mp bnd).1]⟩

#print axioms forced_fit
#print axioms width_lower
#print axioms fixed_upper
end
end Passive.Sensor
