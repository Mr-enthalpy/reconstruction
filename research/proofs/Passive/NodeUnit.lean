import Passive.NodeEdge

namespace Passive.Nodes
noncomputable section
open Real Leak Long Finset
variable {a b t : ℝ} {k : ℕ}

theorem finite_geom (ht : 0 ≤ t) (tb : t ≤ b) (hb : b < 1) (n : ℕ) :
    len (powers n t) * √(1-b^2) ≤ 1 := by
  have h : 0 < 1-b^2 := by nlinarith
  rw [← sq_le_sq₀ (mul_nonneg (pos _) (sqrt_nonneg _)) zero_le_one,mul_pow,sq,
    sq_sqrt h.le,one_pow]
  change (∑ i : Fin n, ((-t)^i.val)^2)*(1-b^2) ≤ 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_pow,Fin.val_succ,pow_succ (-t),mul_pow,
      ← sum_mul]
    have d := mul_le_mul_of_nonneg_right ih (sq_nonneg t)
    nlinarith

theorem equation8 (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hk : 0 < k) :
    √(1-b^2) / len (discard a b k) ≤ W a b k (k+1) ∧
    W a b k (k+1) ≤ 1 / len (discard a b k) := by
  obtain ⟨_,hn,e,_⟩ := edge_exact lo ab hk
  refine ⟨?_,(absolute lo hi (by omega : 0 < k+1) k).1.trans_eq e⟩
  have h : 0 < √(1-b^2) := sqrt_pos.mpr (by nlinarith)
  rw [div_le_iff₀ hn,mul_comm]
  apply fit_inf hn
  rintro r ⟨hr,A,f⟩
  have u : best (Set.Icc a b) k (k+1) ≤ r / √(1-b^2) := by
    refine csInf_le ⟨0,fun _ ⟨_,a⟩ => a.1⟩ ⟨A,by positivity,fun t ht => ?_⟩
    obtain ⟨x,hx⟩ := f ⟨t,ht⟩
    refine ⟨x,hx.trans ?_⟩
    rw [le_div_iff₀ h,mul_assoc]
    exact mul_le_of_le_one_right hr (finite_geom (lo.trans ht.1) ht.2 (by linarith) _)
  rw [e,div_le_div_iff₀ hn h,one_mul,mul_comm r] at u
  exact u

#print axioms finite_geom
#print axioms equation8
end
end Passive.Nodes
