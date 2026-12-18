import Passive.Regularity

namespace Passive.Sensor
noncomputable section
open Split Kernel
variable {d n : ℕ} {t : ℝ}

def embed (j : Fin d → Fin n) : Space d →ₗ[ℝ] Space n where
  toFun x := ∑ i, x i • source (j i)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem embed_dot (j : Fin d → Fin n) (w : Space n) (x : Space d) :
    inner ℝ w (embed j x) = ∑ i, x i * w (j i) := by
  change inner ℝ w (∑ i, x i • source (j i)) = _
  simp [inner_sum,real_inner_smul_right,source,EuclideanSpace.inner_single_right]

theorem embed_apply {j : Fin d → Fin n} (inj : Function.Injective j)
    (x : Space d) (i : Fin d) : (embed j x) (j i) = x i := by
  have h := embed_dot j (source (j i)) x
  simpa [source,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,inj.eq_iff] using h

theorem embed_norm {j : Fin d → Fin n} (inj : Function.Injective j) (x : Space d) :
    ‖embed j x‖ = ‖x‖ := by
  have eq : ‖embed j x‖^2 = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,embed_dot,EuclideanSpace.norm_sq_eq]
    simp only [embed_apply inj,Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
  nlinarith [norm_nonneg (embed j x),norm_nonneg x]

def geom (n : ℕ) (t : ℝ) : Space n := WithLp.toLp 2 fun i => (-t)^i.val

theorem geom_sq (lo : 0 ≤ t) (hi : t ≤ 1/4) (n : ℕ) : ‖geom n t‖^2 ≤ 16/15 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  change ∑ i : Fin n, ((-t)^i.val)^2 ≤ _
  induction n with
  | zero => simp;norm_num
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_pow,Fin.val_succ,pow_succ (-t),mul_pow,← Finset.sum_mul]
    have q := mul_le_mul_of_nonneg_right ih (sq_nonneg (-t))
    nlinarith

def idealCamera (d : ℕ) : Camera d (d+1) :=
  ⟨embed Fin.succ, embed Fin.castSucc⟩

theorem geom_zero (t : ℝ) (x : Space d) :
    inner ℝ (geom (d+1) t) ((idealCamera d).op t x) = 0 := by
  simp only [idealCamera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_right,real_inner_smul_right,embed_dot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  change x i * (-t)^(i.val+1)+t*(x i * (-t)^i.val) = 0
  rw [pow_succ]
  ring

theorem geom_response (lo : 0 ≤ t) (hi : t ≤ 1/4)
    {x : Space (d+1)} (hx : Valid 0 x) :
    9/20 ≤ inner ℝ (geom (d+2) t) ((idealCamera (d+1)).slope x) := by
  let w := geom (d+2) t
  let v := source (0 : Fin (d+2))
  have dot : inner ℝ w v = 1 := by
    simp [w,v,source,EuclideanSpace.inner_single_right,geom]
  have tail : ‖w-v‖ ≤ 11/40 := by
    have h : ‖w‖^2 ≤ 16/15 := geom_sq lo hi _
    have eq : ‖w-v‖^2 = ‖w‖^2-1 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
        dot,real_inner_comm w v,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
        show ‖v‖ = 1 from source_norm _]
      ring
    nlinarith
  let y := (idealCamera (d+1)).slope x
  have yn : ‖y‖ ≤ 2 := (embed_norm (Fin.castSucc_injective _) x).le.trans hx.2.2
  have zero : inner ℝ v y = x 0 := by
    change inner ℝ (source (Fin.castSucc (0 : Fin (d+1)))) (embed Fin.castSucc x) = _
    simp [source,EuclideanSpace.inner_single_left]
    exact embed_apply (Fin.castSucc_injective _) x 0
  have h := (abs_real_inner_le_norm (w-v) y).trans
    (mul_le_mul tail yn (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,zero] at h
  change 9/20 ≤ inner ℝ w y
  linarith [(abs_le.mp h).1,hx.2.1]

theorem ideal_ref (lo : 0 ≤ t) (hi : t ≤ 1/4) (d : ℕ) :
    Reference 0 ((idealCamera (d+1)).op t) (idealCamera (d+1)).slope (geom (d+2) t) := by
  have dist (x : Space (d+1)) :
      ‖(idealCamera (d+1)).op t x - embed Fin.succ x‖ ≤ 1/4*‖x‖ := by
    simp only [idealCamera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,
      add_sub_cancel_left,norm_smul_of_nonneg lo,embed_norm (Fin.castSucc_injective _)]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  refine ⟨?_,?_,?_,?_,geom_zero t,fun _ hx => geom_response lo hi hx⟩
  · intro x
    have q := norm_le_norm_sub_add (embed Fin.succ x) ((idealCamera (d+1)).op t x)
    rw [norm_sub_rev,embed_norm (Fin.succ_injective _)] at q
    linarith [dist x]
  · intro x
    have q := norm_le_norm_sub_add ((idealCamera (d+1)).op t x) (embed Fin.succ x)
    rw [embed_norm (Fin.succ_injective _)] at q
    linarith [dist x]
  · intro x
    rw [one_mul]
    exact (embed_norm (Fin.castSucc_injective _) x).le
  · nlinarith [geom_sq lo hi (d+2)]

theorem regular_shift {a b τ L : ℝ} {C : Camera (d+1) (d+2)}
    (lo : 0 ≤ a) (hi : b ≤ 1/4)
    (ek : ∀ t : Ratios a b, Cap (C.op t-(idealCamera (d+1)).op t) (1/100))
    (ed : Cap (C.slope-(idealCamera (d+1)).slope) (1/100))
    (ht : 0 < τ) (hl : 2 ≤ L) (room : 2*τ ≤ b-a) (short : τ*L*(2*L) ≤ 1/2) :
    ∃ N : Ratios a b → Space (d+2), Regular 0 C N τ L :=
  regular_of_perturbation (W := fun u => geom (d+2) u) rfl
    (fun u => ideal_ref (lo.trans u.property.1) (u.property.2.trans hi) d)
    ek ed ht hl room short

#print axioms ideal_ref
#print axioms regular_shift
#print axioms geom_response
end
end Passive.Sensor
