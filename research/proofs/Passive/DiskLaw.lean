import Passive.DiskRegular

namespace Passive.DiskWindow
noncomputable section
open Sensor Filter Rates Quantile Real Long
open scoped Topology
variable {c a b α r : ℝ} {d k : ℕ → ℕ}

def error (a b c : ℝ) (d k : ℕ) (ε : ℝ) :=
  risk 0 (fun _ : Unit => camera (d+1) c) a b ε k

theorem law {ε : ℕ → ℝ} (hc : 0 ≤ c) (cu : c ≤ 1/4)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (top : ratio c b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ha : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α))
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    Rate k (fun i => error a b c (d i) (k i) (ε i))
      (min 1 (max (exp (-Q (ratio c a) (ratio c b) α)) r)) := by
  choose N reg same using fun i => regular hc cu lo ab hi top (d i)
  apply fixed_rate hk ab (by linarith) reg _ er he
  have e : (fun i => Leak.width (k i) (curve (N i))) =
      (fun i => W (ratio c a) (ratio c b) (k i) (d i+2)) :=
    funext fun i => (same i _).trans (interval hc (by linarith) lo ab _ _)
  rw [e]
  have p := (order hc (by linarith) lo (lo.trans ab.le)).mpr ab
  exact at_ratio (by unfold ratio; positivity) p top hk hp hd ha

theorem edge (hc : 0 ≤ c) (cu : c ≤ 1/4)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (top : ratio c b ≤ 1/4) :
    Rate (fun i => i+1) (fun i => error a b c i (i+1) 0)
      (exp (-Exterior.endpoint (ratio c a) (ratio c b))) := by
  have hk : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have ha : Tendsto (fun i => mass (i+2) (i+1)) atTop (𝓝 1) := by
    simpa [Nodes.N,Nodes.K] using Nodes.proportions (k := 1) (by decide) 0
  have hz : Rate (fun i => i+1) (fun _ => 0) 0 := by
    unfold Rate
    simp only [Real.zero_rpow (by positivity : (((_ : ℕ)+1:ℕ):ℝ)⁻¹ ≠ 0)]
    exact tendsto_const_nhds
  have h := law hc cu lo ab hi top (d := fun i => i) hk (fun i => by omega)
    (fun i => Nat.lt_succ_self (i+1)) ha (fun _ => le_rfl) hz
  have p := Exterior.endpoint_pos (show 0 ≤ ratio c a by unfold ratio; positivity)
    ((order hc (by linarith) lo (lo.trans ab.le)).mpr ab)
  simp only [Q,if_true,max_eq_left (exp_pos _).le,
    min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr p.le))] at h
  exact h

def edgeError (c : ℝ) (i : ℕ) := error 0 (1/8) c i (i+1) 0

theorem distinct :
    Rate (fun i => i+1) (edgeError 0) (exp (-Exterior.height 17)) ∧
    Rate (fun i => i+1) (edgeError (1/10)) (exp (-Exterior.height 19)) ∧
    exp (-Exterior.height 19) < exp (-Exterior.height 17) := by
  refine ⟨?_,?_,?_⟩
  · have h := edge (c := 0) (a := 0) (b := 1/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [ratio])
    norm_num [Exterior.endpoint,ratio] at h
    exact h
  · have h := edge (c := 1/10) (a := 0) (b := 1/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [ratio])
    norm_num [Exterior.endpoint,ratio] at h
    exact h
  · rw [exp_lt_exp,neg_lt_neg_iff,Exterior.height,Exterior.height]
    exact log_lt_log (by positivity) (by
      linarith [sqrt_le_sqrt (by norm_num : (17:ℝ)^2-1 ≤ 19^2-1)])

#print axioms law
#print axioms edge
#print axioms distinct
end
end Passive.DiskWindow
