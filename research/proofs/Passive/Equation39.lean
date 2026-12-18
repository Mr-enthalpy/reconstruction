import Passive.Response

/-! Finite-dimensional version of (39). All analytic estimates needed
from a concrete kernel family are explicit hypotheses. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak Coherent
variable {Θ : Type} {d n k : ℕ} {a b τ L ε R δ s t : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

theorem equation39 {P : Sheet Θ d n a b} (rep : Represents P C L)
    (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (tight : Diameter P.distance δ) (hε : 0 ≤ ε) (short : b-a ≤ 1)
    (radius : 0 ≤ R) (margin : 2*R ≤ b-a) (small : R ≤ 1/8)
    (contract : invBound τ L*(L*(8*δ)+2*R*L) ≤ 1/2)
    (start : invBound τ L*(L*(8*δ)*2) ≤ R/2)
    (h : s < t) (span : t-s ≤ 1) {m : ℕ} {i j : Fin 3}
    (sep : Separates P s t m i j)
    (hi : Checks P (norms θ) s t m i) (hj : Checks P (norms θ) s t m j) (k : ℕ) :
    let S := min 1 (width k (curve (norms θ))+ε+δ)
    let J := risk o C a b ε k
    τ*(t-s)*S/98308 ≤ J ∧ J ≤ 32*L*S/τ := by
  have ht := (reg θ).scale
  have hl := (reg θ).pos
  have hab := (reg θ).interval
  have hp := sub_pos.mpr h
  have hd : 0 ≤ δ := by simpa [Sheet.distance,size] using tight.1 θ θ
  have near := sheet_near rep (reg θ) tight
  have loc : Local C θ a b τ L R (L*(8*δ)) :=
    ⟨radius,margin,small,by positivity,near,contract,start⟩
  obtain ⟨vis,hn⟩ := leakage_exact reg θ
  have diameter := probes_control rep vis.1 hn tight h sep hi hj
  let W := width k (curve (norms θ))
  constructor
  · apply le_csInf (show (radii o C a b ε k).Nonempty from ⟨_,prior hab.le⟩)
    intro r hr
    have w : τ*W ≤ 2*r := width_lower (reg θ) hε hr
    have c := visible_lower reg loc vis hn hε hr
    obtain ⟨r0,A,ach⟩ := hr
    have e := noise_lower (reg θ) hε ach
    have d : τ*((t-s)*δ) ≤ 98304*r := by
      have p : (t-s)*δ ≤ 98304*(L*r) := by linarith
      linarith [mul_le_mul_of_nonneg_left p ht.le,mul_le_mul_of_nonneg_right (reg θ).weak r0]
    change τ*(t-s)*min 1 (W+ε+δ)/98308 ≤ r
    rcases le_total ε 1 with h|h
    · rw [min_eq_right h] at e
      linarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (W+ε+δ)) (mul_pos ht hp).le,
        mul_le_mul_of_nonneg_left w hp.le,mul_le_mul_of_nonneg_left e hp.le,
        mul_le_mul_of_nonneg_right span r0]
    · rw [min_eq_left h] at e
      linarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (W+ε+δ)) (mul_pos ht hp).le,
        mul_le_mul_of_nonneg_left span ht.le]
  · rw [le_div_iff₀ ht,mul_comm]
    change τ*risk o C a b ε k ≤ 32*L*min 1 (W+ε+δ)
    rcases le_total 1 (W+ε+δ) with h|h
    · rw [min_eq_left h]
      have bnd : risk o C a b ε k ≤ (b-a)/2 := risk_le (prior hab.le)
      linarith [mul_le_mul_of_nonneg_left bnd ht.le,mul_le_mul_of_nonneg_left short ht.le,
        (reg θ).large,(reg θ).room]
    · rw [min_eq_right h]
      have w : 0 ≤ L*W := by
        apply fit_inf hl
        intro r hr
        exact mul_nonneg hl.le hr.1
      have u : τ*risk o C a b ε k ≤ 4*L*(W+ε+8*δ) :=
        joint_upper (reg θ) near hε (by positivity)
      linarith [mul_nonneg hl.le hε]

#print axioms equation39
end
end Passive.Sensor
