import Passive.NodeSigns

namespace Passive.Nodes
noncomputable section
open Finset Polynomial Leak Module
variable {k n : ℕ} {p : ℝ[X]} {v : Fin (k+1) → ℝ} {s : Fin k → ℝ}

def vec (n : ℕ) (p : ℝ[X]) : V n := fun j => p.coeff j.val

def test (u : V n) : V n →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp [dot,mul_add,sum_add_distrib]
  map_smul' c x := by simp [dot,mul_sum,mul_left_comm]

theorem test_eval (hp : p.natDegree < n) (t : ℝ) :
    test (vec n p) (Long.powers n t) = p.eval (-t) := by
  rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range]
  rfl

theorem perpendicular (A : V k →ₗ[ℝ] V (k+1)) :
    ∃ u : V (k+1), 0 < len u ∧ ∀ x, test u (A x) = 0 := by
  let e := Pi.basisFun ℝ (Fin k)
  obtain ⟨u,j,zero,hj,_⟩ := dependence (fun i l => A (e l) i)
  refine ⟨u,(pos u).lt_of_ne ?_,fun x => ?_⟩
  · intro q
    rw [zero_of u q.symm] at hj
    simp at hj
  have ann (l) : test u (A (e l)) = 0 := by
    simpa [test,dot,Finset.sum_apply] using congrFun zero l
  rw [← e.sum_repr x,map_sum,map_sum]
  simp [ann]

theorem sharp_lower (hv : StrictAnti v) (neg : ∀ i, v i ≤ 0)
    (hp : p.natDegree < k+1) (alt : ∀ i, p.eval (v i) = (-1:ℝ)^i.val)
    {A : V k →ₗ[ℝ] V (k+1)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∃ x, len (Long.powers (k+1) (-v i) - A x) ≤ r) :
    1 ≤ r * len (vec (k+1) p) := by
  obtain ⟨u,hu,ann⟩ := perpendicular A
  have bd (i) : |∑ l, u l * v i ^ l.val| ≤ len u*r := by
    obtain ⟨x,hx⟩ := h i
    let y := Long.powers (k+1) (-v i) - A x
    have q : |test u y| ≤ len u*len y := by
      rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hu.le (pos _)),sq_abs,mul_pow,sq,sq]
      exact sum_mul_sq_le_sq_mul_sq univ u y
    apply le_trans _ (mul_le_mul_of_nonneg_left hx hu.le)
    unfold y at q
    rw [map_sub,ann,sub_zero] at q
    simpa [test,dot,Long.powers,Sensor.coords,Sensor.geom] using q
  have e : len u ≤ len u*r * len (vec (k+1) p) := by
    rw [← sq_le_sq₀ hu.le (mul_nonneg (by positivity) (pos _)),sq,mul_pow,sq,E,E,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sq_abs,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (envelope hv neg hp alt u bd j) _
  apply le_of_mul_le_mul_left _ hu
  rwa [mul_one,← mul_assoc]

theorem synth_pair (hp : p.natDegree < n) (s : Fin k → ℝ) (x : V k) :
    test (vec n p) (synthesis n s x) = ∑ i, p.eval (-s i) * x i := by
  change (∑ j : Fin n, p.coeff j.val * ∑ i, (-s i)^j.val * x i) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' hp,← Fin.sum_univ_eq_sum_range,sum_mul]
  simp only [mul_assoc]

theorem synthesis_injective (hs : Function.Injective s) :
    Function.Injective (synthesis (k+1) s) := by
  let z := fun i => -s i
  have hz : Function.Injective z := fun _ _ e => hs (neg_injective e)
  have one (i : Fin k) (x : V k) :
      test (vec (k+1) (Lagrange.basis univ z i)) (synthesis (k+1) s x) = x i := by
    rw [synth_pair (by
      rw [Lagrange.natDegree_basis hz.injOn (mem_univ _),card_univ,Fintype.card_fin]
      omega),sum_eq_single_of_mem i (mem_univ _)]
    · change (Lagrange.basis univ z i).eval (z i) * _ = _
      rw [Lagrange.eval_basis_self hz.injOn (mem_univ _),one_mul]
    · intro j _ ne
      change (Lagrange.basis univ z i).eval (z j) * _ = _
      rw [Lagrange.eval_basis_of_ne ne.symm (mem_univ _),zero_mul]
  intro x y e
  funext i
  rw [← one i x,← one i y,e]

#print axioms sharp_lower
#print axioms synthesis_injective
end
end Passive.Nodes
