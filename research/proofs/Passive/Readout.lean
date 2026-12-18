import Passive.Common

/-! Direct readout upper bound. It is global: neither proximity of
states, a common orientation nor a nominal camera is needed here. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r e R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

theorem reversed {u v : Space n} (h : Aligned u v e) : Aligned v u e := by
  unfold Aligned
  rw [norm_sub_rev,add_comm]
  exact h

theorem approx_norm {u v : Space n} (h : Aligned u v e) (unit : ‖u‖ = 1) :
    ‖v‖ ≤ 1+e := by
  rcases h with a|a
  · rw [norm_sub_rev] at a
    linarith [norm_le_norm_sub_add v u]
  · rw [add_comm,← sub_neg_eq_add] at a
    have q := norm_le_norm_sub_add v (-u)
    rw [norm_neg] at q
    linarith

theorem common_decoder (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (he : 0 ≤ e) {A : V k →ₗ[ℝ] Space n}
    (good : ∀ t, ∃ v, ∀ μ, Aligned (norms μ t) (A v) e) :
    Can (Read (read A) (Obs o C a b ε)) ((2*L*e+(1+e)*ε)/τ) := by
  rw [compressed_iff RealWindow.complete_real]
  rintro y z t s ⟨ht,μ,x,hx,p⟩ ⟨hs,ν,w,hw,q⟩ same
  let u : Ratios a b := ⟨s,hs⟩
  let v : Ratios a b := ⟨t,ht⟩
  let f := (C μ).op t x
  let g := (C ν).op s w
  obtain ⟨c,hc⟩ := good u
  let m := A c
  have readEq : inner ℝ m y = inner ℝ m z := by
    rw [real_inner_comm,real_inner_comm z m]
    exact LinearMap.congr_fun same c
  have norm : ‖m‖ ≤ 1+e := approx_norm (hc μ) ((reg μ).unit u)
  have diff (i j : Space n) (h : ‖i-j‖ ≤ ε) :
      |inner ℝ m i - inner ℝ m j| ≤ (1+e)*ε := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul norm h (norm_nonneg _) (by positivity))
  have df := diff y f p
  have dg := diff z g q
  have fn : ‖f‖ ≤ L*2 := ((reg μ).gain v x).trans
    (mul_le_mul_of_nonneg_left hx.2.2 (reg μ).pos.le)
  have gn : ‖g‖ ≤ L*2 := ((reg ν).gain u w).trans
    (mul_le_mul_of_nonneg_left hw.2.2 (reg ν).pos.le)
  have b : |inner ℝ m g| ≤ e*‖g‖ := by
    have l := aligned_dot (y := g) (reversed (hc ν))
    rwa [show inner ℝ (norms ν u) g = 0 from (reg ν).normal u w,abs_zero,zero_add] at l
  have a1 : |inner ℝ m f| ≤ e*‖g‖ + 2*((1+e)*ε) := by
    obtain ⟨b1,b2⟩ := abs_le.mp b
    obtain ⟨d1,d2⟩ := abs_le.mp df
    obtain ⟨g1,g2⟩ := abs_le.mp dg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have a2 := aligned_dot (y := f) (hc μ)
  have sh := shift (C μ) s (t-s) x
  rw [add_sub_cancel] at sh
  have eq : inner ℝ (norms μ u) f = (t-s)*inner ℝ (norms μ u) ((C μ).slope x) := by
    unfold f
    rw [sh,inner_add_right,real_inner_smul_right,show inner ℝ (norms μ u) ((C μ).op s x) = 0
      from (reg μ).normal u x,zero_add]
  rw [eq,abs_mul] at a2
  have bnd : |t-s| ≤ 2*((2*L*e+(1+e)*ε)/τ) := by
    rw [← mul_div_assoc,le_div_iff₀ (reg μ).scale]
    change _ ≤ |inner ℝ m f| + e*‖f‖ at a2
    linarith [mul_le_mul_of_nonneg_left ((reg μ).transverse u x hx) (abs_nonneg (t-s)),
      mul_le_mul_of_nonneg_left fn he,mul_le_mul_of_nonneg_left gn he]
  exact ⟨(abs_le.mp bnd).2,by linarith [(abs_le.mp bnd).1]⟩

theorem global_upper (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (ht : 0 < τ) (hl : 1 ≤ L) (hε : 0 ≤ ε) (k : ℕ) :
    τ*risk o C a b ε k ≤ 2*L*shared k norms + 2*ε := by
  let J := risk o C a b ε k
  have pos : 0 < 2*L+ε := by linarith
  have ne : {e | Common k norms e}.Nonempty := by
    refine ⟨1,zero_le_one,0,fun t => ⟨0,fun μ => Or.inl ?_⟩⟩
    simp [(reg μ).unit]
  have q : (τ*J-ε)/(2*L+ε) ≤ shared k norms := by
    apply le_csInf ne
    rintro e ⟨he,A,h⟩
    have d : J ≤ (2*L*e+(1+e)*ε)/τ := by
      have p : 0 < L := by linarith
      exact risk_le ⟨by positivity,A,common_decoder reg he h⟩
    rw [div_le_iff₀ pos]
    linarith [(le_div_iff₀ ht).mp d]
  have one : shared k norms ≤ 1 := by
    apply csInf_le (show BddBelow {r | Common k norms r} from ⟨0,fun _ p => p.1⟩)
    refine ⟨zero_le_one,0,fun t => ⟨0,fun μ => Or.inl ?_⟩⟩
    simp [(reg μ).unit]
  unfold J at q
  linarith [(div_le_iff₀ pos).mp q,mul_le_mul_of_nonneg_left one hε]

theorem common_risk (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (loc : Local C θ a b τ L R δ)
    (hε : 0 ≤ ε) (short : b-a ≤ 1) (k : ℕ) :
    let S := min (b-a) (shared k norms+ε)
    let J := risk o C a b ε k
    τ*S/36 ≤ J ∧ J ≤ 2*L*S/τ := by
  have ht := (reg θ).scale
  have hl := (reg θ).large
  have hab := (reg θ).interval
  constructor
  · apply le_csInf (show (radii o C a b ε k).Nonempty from ⟨_,prior hab.le⟩)
    intro r hr
    have w := width_lower (reg θ) hε hr
    obtain ⟨vis,hn⟩ := leakage_exact reg θ
    have leak := visible_lower reg loc vis hn hε hr
    have q := (common_upper reg θ k).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((angle_lower reg θ).trans
        (mul_le_mul_of_nonneg_left leak (by linarith : 0 ≤ 2*L))) (by norm_num : (0:ℝ) ≤ 2)))
    obtain ⟨r0,A,ach⟩ := hr
    have e := noise_lower (reg θ) hε ach
    rcases le_total ε 1 with h|h
    · rw [min_eq_right h] at e
      linarith [mul_le_mul_of_nonneg_left (min_le_right (b-a) (shared k norms+ε)) ht.le,
        mul_le_mul_of_nonneg_left q ht.le,mul_le_mul_of_nonneg_right (reg θ).short r0]
    · rw [min_eq_left h] at e
      linarith [mul_le_mul_of_nonneg_left
        ((min_le_left (b-a) (shared k norms+ε)).trans short) ht.le]
  · rw [le_div_iff₀ ht,mul_comm]
    rcases le_total (b-a) (shared k norms+ε) with h|h
    · rw [min_eq_left h]
      have bnd : risk o C a b ε k ≤ (b-a)/2 := risk_le (prior hab.le)
      have u : τ ≤ 2*L := by linarith [(reg θ).room]
      linarith [mul_le_mul_of_nonneg_left bnd ht.le,
        mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hab.le),mul_pos ht (sub_pos.mpr hab)]
    · rw [min_eq_right h]
      linarith [global_upper reg ht hl hε k,mul_le_mul_of_nonneg_right hl hε]

#print axioms common_decoder
#print axioms global_upper
#print axioms common_risk
end
end Passive.Sensor
