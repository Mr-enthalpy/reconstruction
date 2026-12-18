import Passive.Expansion

namespace Passive.Exterior
noncomputable section
open Polynomial Finset Sensor Principal Leak Real
variable {n k : ℕ}

def encode (n : ℕ) : V n →ₗ[ℝ] ℝ[X] where
  toFun v := ∑ i, C (v i) * X ^ i.val
  map_add' v w := by simp [add_mul,sum_add_distrib]
  map_smul' r v := by simp [smul_eq_C_mul,mul_sum,mul_assoc]

def take (n : ℕ) : ℝ[X] →ₗ[ℝ] V n where
  toFun p i := p.coeff i.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem readback (v : V n) : take n (encode n v) = v := by
  ext i
  simp [take,encode,Fin.val_inj]

theorem recover {p : ℝ[X]} (h : p.natDegree < n) : encode n (take n p) = p := by
  change (∑ i : Fin n, C (p.coeff i.val) * X ^ i.val) = p
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' h).symm

theorem degree (v : V n) (hn : 0 < n) : (encode n v).natDegree < n := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hn (show 0 < 1 by decide))
  refine natDegree_sum_le_of_forall_le univ (fun i : Fin n => C (v i) * X ^ i.val) ?_
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)

def poly (n : ℕ) : Space n →ₗ[ℝ] ℝ[X] := (encode n).comp (coords n).toLinearMap

theorem value (v : Space n) (t : ℝ) :
    (poly n v).eval (-t) = inner ℝ (Arc.raw n 0 t) v := by
  rw [Arc.raw_dot,Arc.raw_zero]
  simp [poly,encode,geom,coords,eval_finset_sum]

theorem side (v : Space n) {z : ℝ} (hz : |z| ≤ 1) :
    |(poly n v).eval z| ≤ n * ‖v‖ := by
  change |(∑ i : Fin n, C (v i) * X^i.val).eval z| ≤ _
  rw [eval_finset_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i : Fin n => |(C (v i) * X^i.val).eval z|) ‖v‖ (by
      intro i _
      simp only [eval_mul,eval_C,eval_pow,eval_X,abs_mul,abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) hz)).trans (by simpa using PiLp.norm_apply_le v i))

theorem top {G : Space n →ₗ[ℝ] Space n} (h : G.IsSymmetric) (hk : k < n) (x : V (k+1)) :
    let p := columns (axes h) hk x
    values h ⟨k,hk⟩ * ‖p‖^2 ≤ inner ℝ p (G p) := by
  let b := axes h
  let p := columns b hk x
  change values h ⟨k,hk⟩ * ‖p‖^2 ≤ inner ℝ p (G p)
  rw [decompose h,parseval b,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i.val ≤ k
  · exact mul_le_mul_of_nonneg_right
      (h.eigenvalues_antitone (dim n) (show i ≤ (⟨k,hk⟩ : Fin n) from hi)) (sq_nonneg _)
  have z : inner ℝ (b i) p = 0 := by
    change inner ℝ (b i) (∑ j, x j • b (Fin.castLE hk j)) = 0
    rw [inner_sum]
    apply sum_eq_zero
    intro j _
    have ne : i ≠ Fin.castLE hk j := by
      intro he
      apply hi
      rw [he]
      exact Nat.le_of_lt_succ j.isLt
    rw [real_inner_smul_right,b.orthonormal.2 ne,mul_zero]
  change values h _ * (inner ℝ (b i) p)^2 ≤ values h i * (inner ℝ (b i) p)^2
  simp [z]

theorem intersect {G : Space n →ₗ[ℝ] Space n} (h : G.IsSymmetric) (hk : k < n)
    (W : ℝ[X]) (hw : W.natDegree ≤ k) (nz : W ≠ 0) :
    ∃ (v : Space n) (p : ℝ[X]), v ≠ 0 ∧ p.natDegree < n-k ∧
      poly n v = W * p ∧ values h ⟨k,hk⟩ * ‖v‖^2 ≤ inner ℝ v (G v) := by
  let A := columns (axes h) hk
  let B := (take n).comp ((LinearMap.mul ℝ ℝ[X] W).comp (encode (n-k)))
  let L : V (k+1) × V (n-k) →ₗ[ℝ] V n :=
    ((coords n).toLinearMap.comp A).coprod (-B)
  have fail : ¬ Function.Injective L := by
    intro inj
    have q := LinearMap.finrank_le_finrank_of_injective inj
    simp [V,Module.finrank_prod] at q
    omega
  rw [injective_iff_map_eq_zero] at fail
  push Not at fail
  obtain ⟨⟨x,y⟩,eq,ne⟩ := fail
  have e : coords n (A x) = take n (W * encode (n-k) y) := sub_eq_zero.mp eq
  have d := degree y (Nat.sub_pos_of_lt hk)
  have r : poly n (A x) = W * encode (n-k) y := by
    change encode n (coords n (A x)) = _
    rw [e]
    exact recover (natDegree_mul_le.trans_lt (by omega))
  refine ⟨A x,_,?_,d,r,top h hk x⟩
  intro z
  rw [z,map_zero] at r
  have hy := (mul_eq_zero.mp r.symm).resolve_left nz
  have u : y = 0 := by rw [← readback y,hy,map_zero]
  have v : x = 0 := funext (Fintype.linearIndependent_iff.mp
    ((axes h).orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)) x z)
  exact ne (by simp [u,v])

#print axioms intersect
end
end Passive.Exterior
