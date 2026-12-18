import Passive.Leakage

/-! Derive a common sign at each ratio from the local operator budget. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r Δ R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}
  {A : V k →ₗ[ℝ] Space n}

structure Local (C : Θ → Camera d n) (θ : Θ) (a b τ L R δ : ℝ) : Prop where
  radius : 0 ≤ R
  margin : 2*R ≤ b-a
  small : R ≤ 1/8
  nonneg : 0 ≤ δ
  neighborhood : ∀ μ (t : Ratios a b), Cap ((C μ).op t - (C θ).op t) δ
  contract : invBound τ L*(δ+2*R*L) ≤ 1/2
  start : invBound τ L*(δ*2) ≤ R/2

theorem one_sign (f : Space d →ₗ[ℝ] ℝ) (ht : 0 < τ)
    (h : ∀ x, Valid o x → τ ≤ |f x|) (hp : 0 ≤ f (source o))
    (x : Space d) (hx : Valid o x) : τ ≤ f x := by
  have p := h _ (source_valid o)
  rw [abs_of_nonneg hp] at p
  by_cases q : 0 ≤ f x
  · simpa [abs_of_nonneg q] using h x hx
  let c := f (source o)/(f (source o)-f x)
  have den : 0 < f (source o)-f x := by linarith
  have hc : 0 ≤ c := div_nonneg hp den.le
  have he : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_iff₀ den).mpr (by linarith))
  have ok : Valid o (c • x + (1-c) • source o) := by
    refine ⟨fun i => add_nonneg (mul_nonneg hc (hx.1 i))
      (mul_nonneg he ((source_valid o).1 i)),?_,?_⟩
    · change 1 ≤ c*x o+(1-c)*source o o
      linarith [mul_le_mul_of_nonneg_left hx.2.1 hc,
        mul_le_mul_of_nonneg_left (source_valid o).2.1 he]
    · apply (norm_add_le _ _).trans
      rw [norm_smul_of_nonneg hc,norm_smul_of_nonneg he,source_norm]
      linarith [mul_le_mul_of_nonneg_left hx.2.2 hc]
  have zero : f (c • x + (1-c) • source o) = 0 := by
    simp only [map_add,map_smul,smul_eq_mul,c]
    field_simp
    ring
  have bad := h _ ok
  rw [zero,abs_zero] at bad
  exact False.elim (ht.not_ge bad)

theorem adjust (reg : Regular o (C θ) (norms θ) τ L)
    (loc : Local C θ a b τ L R δ) (μ : Θ) {x : Space d} (hx : Valid o x) :
    ‖(C μ).slope x - (C θ).slope x‖ ≤ τ/2 := by
  have ht := reg.scale
  have hl := reg.pos
  have hd := loc.nonneg
  have small : 4*δ ≤ R*τ := by
    have one : 1/τ ≤ invBound τ L := by
      unfold invBound
      exact le_add_of_nonneg_right (by positivity)
    have e := mul_le_mul_of_nonneg_right one (show 0 ≤ δ*2 by positivity)
    have e' : (4*δ)/τ ≤ R := by
      rw [div_eq_mul_inv] at e ⊢
      linarith [loc.start]
    exact (div_le_iff₀ ht).mp e'
  let E (t : ℝ) := (C μ).op t x - (C θ).op t x
  have cap (t : Ratios a b) : ‖E t‖ ≤ δ*2 :=
    (loc.neighborhood μ t x).trans (mul_le_mul_of_nonneg_left hx.2.2 hd)
  have hab := reg.interval
  have eq : E b - E a = (b-a) • ((C μ).slope x - (C θ).slope x) := by
    have step (K : Camera d n) := shift K a (b-a) x
    simp only [add_sub_cancel] at step
    unfold E
    rw [step,step,smul_sub]
    abel
  have h := norm_sub_le (E b) (E a)
  rw [eq,norm_smul_of_nonneg (sub_nonneg.mpr hab.le)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith [cap ⟨a,le_rfl,hab.le⟩,cap ⟨b,hab.le,le_rfl⟩,
    mul_le_mul_of_nonneg_right loc.margin ht.le]

theorem oriented (reg : Regular o (C θ) (norms θ) τ L)
    (loc : Local C θ a b τ L R δ) (t : Ratios a b) :
    ∃ N : Space n, ‖N‖ = 1 ∧ (∀ y, |inner ℝ N y| = |inner ℝ (norms θ t) y|) ∧
      (∀ x, inner ℝ N ((C θ).op t x) = 0) ∧
      ∀ μ x, Valid o x → τ/2 ≤ inner ℝ N ((C μ).slope x) := by
  obtain ⟨N,unit,dot,anchor⟩ : ∃ N : Space n, ‖N‖ = 1 ∧
      (∀ y, |inner ℝ N y| = |inner ℝ (norms θ t) y|) ∧
      0 ≤ inner ℝ N ((C θ).slope (source o)) := by
    rcases le_total 0 (inner ℝ (norms θ t) ((C θ).slope (source o))) with p|p
    · exact ⟨_,reg.unit t,fun _ => rfl,p⟩
    · exact ⟨-norms θ t,by rw [norm_neg,reg.unit],fun y => by rw [inner_neg_left,abs_neg],
        by rw [inner_neg_left];linarith⟩
  refine ⟨N,unit,dot,fun x => abs_eq_zero.mp (by rw [dot,reg.normal,abs_zero]),?_⟩
  intro μ x hx
  have h : τ ≤ inner ℝ N ((C θ).slope x) :=
    one_sign ((innerₗ (Space n) N).comp (C θ).slope) reg.scale
      (fun z hz => (reg.transverse t z hz).trans_eq (dot _).symm) anchor x hx
  have q := abs_real_inner_le_norm N ((C μ).slope x - (C θ).slope x)
  rw [unit,one_mul,inner_sub_right] at q
  linarith [(abs_le.mp (q.trans (adjust reg loc μ hx))).1]

#print axioms oriented
end
end Passive.Sensor
