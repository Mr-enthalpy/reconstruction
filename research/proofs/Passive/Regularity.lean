import Passive.Rank

/-! Stability of the one-dimensional normal under an operator perturbation.
Constants are absolute; no d-dependent interior point is needed. -/
namespace Passive.Sensor
noncomputable section
open Split Kernel
variable {d n : ℕ} {o : Fin d}
  {K D K₀ D₀ : Space d →ₗ[ℝ] Space n} {w : Space n}

theorem actual_normal (lower : ∀ x, ‖x‖ ≤ 2*‖K x‖) (slope : Cap D 2)
    (hw : ‖w‖ ≤ 2) (small : ∀ y, |inner ℝ w (K y)| ≤ 1/50*‖y‖)
    (strong : ∀ x, Valid o x → 2/5 ≤ inner ℝ w (D x)) :
    ∃ N : Space n, ‖N‖ = 1 ∧ (∀ y, inner ℝ N (K y) = 0) ∧
      ∀ x, Valid o x → 1/10 ≤ inner ℝ N (D x) := by
  obtain ⟨_,⟨y,rfl⟩,p,hp,eq⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range K) w
  have ann (x : Space d) : inner ℝ p (K x) = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hp _ ⟨x,rfl⟩
  have off : ‖K y‖ ≤ 1/25 := by
    have q := small y
    rw [eq,inner_add_left,ann,add_zero,real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _)] at q
    by_cases hz : K y = 0
    · rw [hz,norm_zero];norm_num
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    linarith [lower y]
  have resp (x : Space d) (hx : Valid o x) : 6/25 ≤ inner ℝ p (D x) := by
    have h := strong x hx
    rw [eq,inner_add_left] at h
    have b : ‖D x‖ ≤ 4 := by linarith [slope x,hx.2.2]
    have e := (le_abs_self _).trans ((abs_real_inner_le_norm (K y) (D x)).trans
      (mul_le_mul off b (norm_nonneg _) (by norm_num)))
    linarith
  have pos : 0 < ‖p‖ := by
    apply norm_pos_iff.mpr
    intro h
    have b := resp _ (source_valid o)
    rw [h,inner_zero_left] at b
    norm_num at b
  have sharp : ‖p‖ ≤ 2 := by
    apply le_of_mul_le_mul_right _ pos
    have q := (le_abs_self _).trans ((abs_real_inner_le_norm w p).trans
      (mul_le_mul_of_nonneg_right hw pos.le))
    rw [eq,inner_add_left,real_inner_comm p (K y),ann,zero_add,real_inner_self_eq_norm_sq] at q
    linarith
  refine ⟨(‖p‖)⁻¹ • p,?_,fun x => ?_,fun x hx => ?_⟩
  · rw [norm_smul_of_nonneg (by positivity : 0 ≤ (‖p‖)⁻¹),inv_mul_cancel₀ pos.ne']
  · rw [real_inner_smul_left,ann,mul_zero]
  · rw [real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ pos]
    linarith [resp x hx]

structure Reference (o : Fin d) (K D : Space d →ₗ[ℝ] Space n) (w : Space n) : Prop where
  lower : ∀ x, 3/4*‖x‖ ≤ ‖K x‖
  upper : Cap K (5/4)
  slope : Cap D 1
  norm : ‖w‖ ≤ 2
  zero : ∀ x, inner ℝ w (K x) = 0
  transverse : ∀ x, Valid o x → 9/20 ≤ inner ℝ w (D x)

theorem transfer_rank (ref : Reference o K₀ D₀ w)
    (ek : Cap (K-K₀) (1/100)) (ed : Cap (D-D₀) (1/100)) :
    (∀ x, ‖x‖ ≤ 2*‖K x‖) ∧ Cap K 2 ∧ Cap D 2 ∧
      ∃ N : Space n, ‖N‖ = 1 ∧ (∀ y, inner ℝ N (K y) = 0) ∧
        ∀ x, Valid o x → 1/10 ≤ inner ℝ N (D x) := by
  have lower (x : Space d) : ‖x‖ ≤ 2*‖K x‖ := by
    have e := ek x
    rw [LinearMap.sub_apply,norm_sub_rev] at e
    linarith [ref.lower x,norm_le_norm_sub_add (K₀ x) (K x),norm_nonneg x]
  have cap : Cap K 2 := by
    intro x
    have e := ek x
    rw [LinearMap.sub_apply] at e
    linarith [ref.upper x,norm_le_norm_sub_add (K x) (K₀ x),norm_nonneg x]
  have slope : Cap D 2 := by
    intro x
    have e := ed x
    rw [LinearMap.sub_apply] at e
    linarith [ref.slope x,norm_le_norm_sub_add (D x) (D₀ x),norm_nonneg x]
  refine ⟨lower,cap,slope,actual_normal lower slope ref.norm ?_ ?_⟩
  · intro y
    have h := (abs_real_inner_le_norm w ((K-K₀) y)).trans
      (mul_le_mul ref.norm (ek y) (norm_nonneg _) (by norm_num))
    rw [LinearMap.sub_apply,inner_sub_right,ref.zero,sub_zero] at h
    linarith
  · intro x hx
    have h := (abs_real_inner_le_norm w ((D-D₀) x)).trans
      (mul_le_mul ref.norm (ed x) (norm_nonneg _) (by norm_num))
    rw [LinearMap.sub_apply,inner_sub_right] at h
    linarith [(abs_le.mp h).1,ref.transverse x hx,hx.2.2]

theorem regular_of_perturbation {a b τ L : ℝ} {C C₀ : Camera d n}
    {W : Ratios a b → Space n} (dim : n = d+1)
    (ref : ∀ t : Ratios a b, Reference o (C₀.op t) C₀.slope (W t))
    (ek : ∀ t : Ratios a b, Cap (C.op t-C₀.op t) (1/100))
    (ed : Cap (C.slope-C₀.slope) (1/100))
    (ht : 0 < τ) (hl : 2 ≤ L) (room : 2*τ ≤ b-a) (short : τ*L*(2*L) ≤ 1/2) :
    ∃ N : Ratios a b → Space n, Regular o C N τ L := by
  have all (t : Ratios a b) := transfer_rank (ref t) (ek t) ed
  choose N hN using fun t => (all t).2.2.2
  have liftCap {T : Space d →ₗ[ℝ] Space n} (h : Cap T 2) : Cap T L :=
    fun x => (h x).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  let t₀ : Ratios a b := ⟨a,le_rfl,by linarith⟩
  refine ⟨N,ht,by linarith,room,short,liftCap (all t₀).2.2.1,
    fun t => liftCap (all t).2.1,fun t => (hN t).1,fun t => (hN t).2.1,?_,?_⟩
  · intro t x hx
    have bound : τ ≤ 1/10 := by
      have a1 := mul_le_mul_of_nonneg_left hl ht.le
      have a2 := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ τ*L from mul_nonneg ht.le (by linarith))
      linarith
    exact (bound.trans ((hN t).2.2 x hx)).trans (le_abs_self _)
  · intro t
    obtain ⟨B,hb,eq⟩ := bounded_inverse dim (all t).1 (hN t).1 (hN t).2.1
    exact ⟨B,fun x => (hb x).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),eq⟩

#print axioms regular_of_perturbation
#print axioms actual_normal
#print axioms transfer_rank
end
end Passive.Sensor
