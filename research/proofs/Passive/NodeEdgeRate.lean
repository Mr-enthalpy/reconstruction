import Passive.NodeEdge

namespace Passive.Nodes
noncomputable section
open Real Leak Exterior Polynomial Finset
variable {a b : ℝ} {k : ℕ}

theorem discard_bound (lo : 0 ≤ a) (ab : a < b) (k : ℕ) :
    let R := exp ((k:ℝ)*Long.Q a b 1)
    len (discard a b k) ≤ R ∧ R/2 ≤ √((k:ℝ)+1)*len (discard a b k) := by
  simp only [Long.Q,if_true,at_one]
  have ha : 1 ≤ offset a b := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
  have hb : 0 ≤ Exterior.scale a b := div_nonneg (by norm_num) (sub_nonneg.mpr ab.le)
  let c := discard a b k
  have g (i) : 0 ≤ c i := (Exterior.positive ha hb k i.val).1
  have e : (wall a b k).eval 1 = ∑ i, c i := by
    rw [eval_eq_sum_range' (wall_degree a b k),← Fin.sum_univ_eq_sum_range]
    simp only [one_pow,mul_one]
    rfl
  constructor
  · have l : len c ≤ ∑ i, c i := by
      rw [← sq_le_sq₀ (pos _) (sum_nonneg fun i _ => g i),sq]
      exact sum_sq_le_sq_sum_of_nonneg (fun i _ => g i)
    rw [← e] at l
    apply l.trans
    obtain ⟨h,q⟩ := Exterior.inverse (show 1 ≤ offset a b+Exterior.scale a b*1 by linarith)
    rw [wall,hyper q.symm,cosh_eq,rate]
    linarith [exp_le_exp.mpr (neg_le_self (mul_nonneg (Nat.cast_nonneg k) h))]
  · have f := wall_big lo ab zero_le_one (le_refl (1:ℝ)) k
    rw [e] at f
    apply f.trans
    rw [← sq_le_sq₀ (sum_nonneg fun i _ => g i) (mul_nonneg (sqrt_nonneg _) (pos _)),
      mul_pow,sq_sqrt (by positivity),sq]
    simpa [E,c] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (k+1) => (1:ℝ)) c

theorem theorem16_edge (lo : 0 ≤ a) (ab : a < b) (hk : 0 < k) :
    let R := exp (-(k:ℝ)*Long.Q a b 1)
    R ≤ best (Set.Icc a b) k (k+1) ∧
    best (Set.Icc a b) k (k+1) = fixed (Set.Icc a b) (k+1) (cheb a b k) ∧
    fixed (Set.Icc a b) (k+1) (cheb a b k) ≤ 2*√((k:ℝ)+1)*R := by
  obtain ⟨_,hn,e,f⟩ := edge_exact lo ab hk
  obtain ⟨l,u⟩ := discard_bound lo ab k
  dsimp only
  rw [f,e,neg_mul,exp_neg,← one_div,mul_one_div]
  exact ⟨one_div_le_one_div_of_le hn l,rfl,(div_le_div_iff₀ hn (exp_pos _)).mpr
    (by linarith)⟩

#print axioms discard_bound
#print axioms theorem16_edge
end
end Passive.Nodes
