import Passive.DiskCamera

namespace Passive.DiskWindow
noncomputable section
open Sensor Leak Long Real
variable {a b c r : ℝ} {d k M : ℕ}

def readout (a b c : ℝ) (k d : ℕ) :=
  width k (fun t : Ratios a b => powers (d+1) (ratio c t))

theorem reference (a b : ℝ) (k d : ℕ) : readout a b 0 k d = Long.W a b k (d+1) := by
  simp [readout,ratio,Long.W]

theorem narrow (lo : 0 ≤ a) (hi : b ≤ 1/4) (hc : 0 ≤ c) (cu : c < 1)
    (cap : d ≤ M*k) :
    readout a b c k d ≤ ((1-c)*4^M)^k := by
  have h (t : Ratios a b) : |1-ratio c t| ≤ 1-c := by
    obtain ⟨l,u⟩ := squeezed hc cu (lo.trans t.property.1)
      (lt_of_le_of_lt (t.property.2.trans hi) (by norm_num))
    rw [abs_of_pos (sub_pos.mpr u)]
    linarith
  rw [mul_pow,← pow_mul]
  exact (short _ h (by linarith) (by linarith) d k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) cap)
      (pow_nonneg (sub_nonneg.mpr cu.le) k))

theorem baseline (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : 0 < k) (kd : k ≤ d) :
    exp (-Q a b 1)^k ≤ 4 * readout a b 0 k d := by
  rw [← exp_nat_mul,← neg_mul_eq_mul_neg,reference]
  have e := (Nodes.theorem16_edge lo ab hk).1.trans
    (Nodes.absolute lo hi (by omega : 0 < k+1) k).2
  have m := Long.mono lo hi (by omega : 0 < k+1) (Nat.succ_le_succ kd) k
  rw [neg_mul] at e
  change Long.W a b k (k+1) ≤ 2 * Long.W a b k (d+1) at m
  linarith

/-- The two kernels are fixed before choosing any k or d. -/
theorem separation (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hr : 0 < r) (ru : r < 1) (M : ℕ) :
    ∃ c : ℝ, 9/10 ≤ c ∧ c < 1 ∧ Set.BijOn (F c) {z | ‖z‖ = 1} {z | ‖z‖ = 1} ∧
      ∀ k d : ℕ, 0 < k → k ≤ d → d ≤ M*k →
        readout a b c k d ≤ 4 * r^k * readout a b 0 k d := by
  let q := exp (-Q a b 1)
  have qp : 0 < q := exp_pos _
  have qu : q < 1 := by
    simp [q,Q,Exterior.endpoint_pos lo ab]
  let c := 1-(r*q/10)/4^M
  have hc9 : 9/10 ≤ c := by
    have e : r*q < 1 := (mul_lt_of_lt_one_right hr qu).trans ru
    have u : (r*q/10)/4^M ≤ 1/10 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (n := M) (by norm_num : (1:ℝ) ≤ 4)]
    unfold c
    linarith
  have hc : 0 < c := by linarith
  have cu : c < 1 := sub_lt_self _ (by positivity)
  refine ⟨c,hc9,cu,circle_image (by rwa [abs_of_pos hc]),?_⟩
  intro k d hk kd cap
  apply (narrow lo hi hc.le cu cap).trans
  have eq : (1-c)*4^M = r*q/10 := by
    unfold c
    rw [sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  rw [eq]
  apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith [mul_pos hr qp] : r*q/10 ≤ r*q) k)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (baseline lo ab hi hk kd) (by positivity : 0 ≤ r^k)).trans_eq
    (by ring)

#print axioms narrow
#print axioms baseline
#print axioms separation
end
end Passive.DiskWindow
