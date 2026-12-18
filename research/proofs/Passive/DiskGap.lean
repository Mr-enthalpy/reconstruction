import Passive.DiskLaw
import Passive.DiskContinuity

namespace Passive.DiskWindow
noncomputable section
open Sensor Filter Rates Quantile Real Long
open scoped Topology
variable {c a b α : ℝ} {d k : ℕ → ℕ}

theorem noiseless (hc : 0 ≤ c) (cu : c ≤ 1/4)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (top : ratio c b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ha : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α)) :
    Rate k (fun i => error a b c (d i) (k i) 0)
      (Long.root (ratio c a) (ratio c b) α) := by
  have hz : Rate k (fun _ => 0) 0 := by
    unfold Rate
    convert (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))) using 1
    funext i
    exact Real.zero_rpow (by have := hp i; positivity)
  have h := law hc cu lo ab hi top hk hp hd ha (fun _ => le_rfl) hz
  have p := (order hc (by linarith) lo (lo.trans ab.le)).mpr ab
  have z := Long.nonneg (by unfold ratio; positivity) p top hk hp hd ha
  rwa [max_eq_left (exp_pos _).le,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr z))] at h

theorem persists :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Ioc (0:ℝ) 1, 1-δ < α →
      Long.root (1/10) (2/9) α < Long.root 0 (1/8) α := by
  have h : Long.root (1/10) (2/9) 1 < Long.root 0 (1/8) 1 := by
    norm_num [Long.root,Q,Exterior.endpoint]
    exact neg_lt_neg_iff.mp (exp_lt_exp.mp distinct.2.2)
  have m : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have g := (continuous_root (a := 1/10) (b := 2/9) (by norm_num) (by norm_num)
    (by norm_num) _ m).tendsto.eventually_lt
    (continuous_root (a := 0) (b := 1/8) (by norm_num) (by norm_num) (by norm_num) _ m).tendsto h
  obtain ⟨δ,p,e⟩ := Metric.mem_nhdsWithin_iff.mp g
  refine ⟨δ,p,fun α ha lt => e ⟨?_,ha⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [ha.2]

theorem pair_rates (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (ha : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α)) :
    Rate k (fun i => error 0 (1/8) 0 (d i) (k i) 0) (Long.root 0 (1/8) α) ∧
    Rate k (fun i => error 0 (1/8) (1/10) (d i) (k i) 0) (Long.root (1/10) (2/9) α) := by
  constructor
  · have h := noiseless (c := 0) (a := 0) (b := 1/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [ratio]) hk hp hd ha
    norm_num [ratio] at h
    exact h
  · have h := noiseless (c := 1/10) (a := 0) (b := 1/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [ratio]) hk hp hd ha
    norm_num [ratio] at h
    exact h

#print axioms noiseless
#print axioms persists
#print axioms pair_rates
end
end Passive.DiskWindow
