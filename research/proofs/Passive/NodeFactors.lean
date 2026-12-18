import Passive.NodeScale

namespace Passive.Nodes
noncomputable section
open Rates Real Filter Topology
variable {k : ℕ} {C : ℝ}

theorem mult_one {f g : ℕ → ℝ} (a : Rate (K k) f 1) (b : Rate (K k) g 1)
    (u : ∀ i, 0 ≤ f i) (v : ∀ i, 0 ≤ g i) : Rate (K k) (fun i => f i*g i) 1 := by
  simpa only [one_mul] using product a b u v

theorem affine (hk : 0 < k) (hc : 0 ≤ C) :
    Rate (K k) (fun i => C*((i:ℝ)+1)+1) 1 := by
  have h := Rates.index (grows hk) (fun i => by unfold K; positivity)
  have u := mult_one (constant (grows hk) (show 0 < C+1 by positivity)) h
    (fun _ => by positivity) (fun _ => by positivity)
  have l := constant (grows hk) one_pos
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply Rates.squeeze l u (fun _ => zero_le_one)
  intro i
  simp only [K,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact ⟨le_add_of_nonneg_left (by positivity),by
    have g := mul_le_mul_of_nonneg_left p (show 0 ≤ (C+1)*((i:ℝ)+1) by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]⟩

theorem factor_rate (hk : 0 < k) (hc : 0 ≤ C) :
    Rate (K k) (fun i => loss ((((i:ℝ)+1)*C)*√2)) 1 := by
  have u := mult_one (constant (grows hk) (by norm_num : (0:ℝ) < 4))
    (affine hk (mul_nonneg hc (sqrt_nonneg 2))) (fun _ => by norm_num) (fun _ => by positivity)
  have g := (show Tendsto _ _ _ from u).pow 12
  rw [one_pow] at g
  have p : Rate (K k) (fun i => (4*((C*√2)*((i:ℝ)+1)+1))^12) 1 := by
    refine g.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [← rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have a := mult_one (constant (grows hk) (exp_pos 2)) p (fun _ => by positivity)
    (fun _ => by positivity)
  simpa only [loss,show ∀ i : ℕ, (i+1:ℝ)*C*√2 = C*√2*(i+1:ℝ) by intro; ring] using a

theorem plus_one (hk : 0 < k) (m : ℕ) :
    Rate (K k) (fun i => (K m i:ℝ)+1) 1 := by
  simpa [K] using affine hk (Nat.cast_nonneg (α := ℝ) m)

theorem array (hk : 0 < k) (m : ℕ) :
    Rate (K k) (fun i => (N k m i:ℝ)) 1 := by
  have e (i) : N k m i = K (k+m) i+1 := by unfold N K; ring
  simpa only [e,Nat.cast_add,Nat.cast_one] using plus_one hk (k+m)

theorem exponential (hk : 0 < k) (v : ℝ) :
    Rate (K k) (fun i => exp (((i:ℝ)+1)*v)) (exp (v/k)) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← exp_mul]
  congr 1
  simp only [K,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

#print axioms factor_rate
#print axioms exponential
end
end Passive.Nodes
