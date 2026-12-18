import Passive.Prefix

namespace Passive.Long
noncomputable section
open Filter Topology Real Quantile Arc Sensor Rates
variable {a b t q : ℝ} {d k : ℕ → ℕ} {M : ℕ}

theorem wn (a b : ℝ) (k n : ℕ) : 0 ≤ W a b k n :=
  le_csInf ⟨1,Leak.feasible _ _⟩ fun _ p => p.1

theorem of_row (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (lim : Tendsto (fun i => -log (row (d i) ab 0 (k i))/(2*(k i:ℝ))) atTop (𝓝 q)) :
    Rate k (fun i => W a b (k i) (d i+2)) (exp (-q)) := by
  obtain ⟨u,hu,ub⟩ := ratio_bound hp ht ratio
  apply spectrum hk hp (fun i => row_pos _ _ _ _) lim
    (by norm_num : (0:ℝ) < 1/2) hu
  intro i
  obtain ⟨N,reg⟩ := prepared (d i) lo ab hi
  have w := shift_width lo ab hi reg (hd i)
  rw [show W a b (k i) (d i+2) = Leak.width (k i) (curve N) from (same lo hi reg).symm]
  constructor
  · linarith [w.1]
  · rw [← mul_assoc]
    exact w.2.trans (mul_le_mul_of_nonneg_right (ub i) (sqrt_nonneg _))

theorem ref_ratio (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hm : 0 < M) :
    Tendsto (fun i => mass (M*k i+2) (k i)) atTop (𝓝 (1/(M:ℝ))) := by
  have z : Tendsto (fun i => 2/(k i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  have h := (tendsto_const_nhds (x := (1:ℝ))).div (z.const_add (M:ℝ)) (by positivity)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have p := hp i
  simp only [Pi.div_apply,mass,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  field_simp

theorem size (k : ℕ) (hm : 0 < M) : k < M*k+2 := by
  have := Nat.mul_le_mul_right k hm
  simpa using (show 1*k < M*k+2 by omega)

def value (a b : ℝ) (M : ℕ) := exp (-Charge.exponent a b (1/(M:ℝ)))

theorem reference (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hm : 1 < M) :
    Rate k (fun i => W a b (k i) (M*k i+2)) (value a b M) := by
  have p : 0 < M := by omega
  have u : 1/(M:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hm)
  have r := ref_ratio hk hp p
  have hn := tendsto_atTop_mono (fun i => (size (k i) p).le) hk
  exact of_row lo ab hi hk hp (fun i => size (k i) p) (by positivity) r
    (Charge.equation7_arc lo ab hi hn (by positivity) u r).2

theorem lower (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hm : 1 < M) :
    exp (-Exterior.endpoint a b) ≤ value a b M := by
  let k := fun i : ℕ => i+1
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hp : ∀ i, 0 < k i := fun i => Nat.succ_pos _
  have r := ref_ratio hk hp (M := 1) zero_lt_one
  simp only [one_mul,Nat.cast_one,div_one] at r
  have l := of_row lo ab hi hk hp (fun i => by omega : ∀ i, k i < k i+2) zero_lt_one r
    (Exterior.last_spectrum lo ab hi hk hp (fun i => by omega) r)
  have u := product (constant hk (by norm_num : (0:ℝ) < 2)) (reference lo ab hi hk hp hm)
    (fun _ => by norm_num) (fun i => wn _ _ _ _)
  rw [one_mul] at u
  apply le_of_tendsto_of_tendsto' l u
  intro i
  exact rpow_le_rpow (wn _ _ _ _) (mono lo hi (by omega)
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) 2) _) (by positivity)

#print axioms reference
#print axioms lower
end
end Passive.Long
