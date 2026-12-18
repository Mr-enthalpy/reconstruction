import Passive.ExteriorLimit

namespace Passive.Exterior
noncomputable section
open Filter Topology Real Quantile Arc Sensor Rates
variable {a b r : ℝ} {d k : ℕ → ℕ}

def endpoint (a b : ℝ) := height ((2+a+b)/(b-a))

theorem at_one (a b : ℝ) : endpoint a b = rate a b 1 := by
  unfold endpoint rate offset scale
  congr 1
  ring

theorem endpoint_pos (lo : 0 ≤ a) (ab : a < b) : 0 < endpoint a b := by
  have g : 1 < (2+a+b)/(b-a) := (one_lt_div (sub_pos.mpr ab)).mpr (by linarith)
  exact log_pos (g.trans_le (le_add_of_nonneg_right (sqrt_nonneg _)))

theorem last_spectrum (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 1)) :
    Tendsto (fun i => -log (row (d i) ab 0 (k i)) / (2*(k i:ℝ))) atTop
      (𝓝 (endpoint a b)) := by
  rw [at_one]
  have h := edge (L := fun i => √(row (d i) ab 0 (k i))) lo ab hk hp hd ratio
    (fun i => sqrt_pos.mpr (row_pos _ _ _ _))
    (fun i => by dsimp only; rw [at_index ab 0 (hd i)]; exact lower lo ab (hd i))
    (fun h hh hu i => by dsimp only; rw [at_index ab 0 (hd i)]; exact upper lo ab hi hh hu (hd i))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  rw [log_sqrt (row_pos _ _ _ _).le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem theorem12_one {ε : ℕ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 1))
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(endpoint a b))) r)) := by
  choose N reg using fun i => prepared (d i) lo ab hi
  obtain ⟨u,hu,ub⟩ := ratio_bound hp zero_lt_one ratio
  apply fixed_rate hk ab (by linarith) reg _ er he
  apply spectrum hk hp (fun i => row_pos _ _ _ _) (last_spectrum lo ab hi hk hp hd ratio)
    (by norm_num : (0:ℝ) < 1/2) hu
  intro i
  have q := shift_width lo ab hi (reg i) (hd i)
  constructor
  · linarith [q.1]
  · rw [← mul_assoc]
    exact q.2.trans (mul_le_mul_of_nonneg_right (ub i) (sqrt_nonneg _))

theorem noiseless (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 1)) :
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b 0 (k i))
      (exp (-(endpoint a b))) := by
  have noise : Rate k (fun _ => 0) 0 := by
    unfold Rate
    convert (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))) using 1
    funext i
    exact Real.zero_rpow (by have := hp i; positivity)
  have h := theorem12_one lo ab hi hk hp hd ratio (fun _ => le_rfl) noise
  rwa [max_eq_left (exp_pos _).le,
    min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr (endpoint_pos lo ab).le))] at h

#print axioms last_spectrum
#print axioms theorem12_one
#print axioms noiseless
end
end Passive.Exterior
