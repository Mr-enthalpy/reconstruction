import Passive.MonicLimit

namespace Passive.Monic
noncomputable section
open Filter Topology
variable {a b r s : ℝ}

theorem J_midpoint (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) (p : 1 ≤ r) (q : 0 ≤ s) :
    2*J a b (r+s) ≤ J a b r + J a b (r+s+s) := by
  let k := fun i : ℕ => i+1
  let d := fun i => ⌊r*(k i:ℝ)⌋₊
  let m := fun i => ⌊s*(k i:ℝ)⌋₊
  let D := fun i => d i+m i
  let E := fun i => D i+m i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have a₀ (i) : k i ≤ d i := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) p)
  have b₀ (i) : k i ≤ d i+2 := by have := a₀ i; omega
  have c₀ (i) : k i ≤ D i+2 := by unfold D; have := a₀ i; omega
  have e₀ (i) : k i ≤ E i+2 := by unfold E; have := c₀ i; omega
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk
  have g : Tendsto (fun i => (d i:ℝ)/(k i:ℝ)) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans p)).comp hn
  have f : Tendsto (fun i => (m i:ℝ)/(k i:ℝ)) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop q).comp hn
  have j : Tendsto (fun i => (D i:ℝ)/(k i:ℝ)) atTop (𝓝 (r+s)) := by
    simpa only [D,Nat.cast_add,add_div] using g.add f
  have w : Tendsto (fun i => (E i:ℝ)/(k i:ℝ)) atTop (𝓝 (r+s+s)) := by
    simpa only [E,Nat.cast_add,add_div] using j.add f
  have x := product_limit l h u hk b₀ p g
  have y := product_limit l h u hk c₀ (by linarith : 1 ≤ r+s) j
  have z := product_limit l h u hk e₀ (by linarith : 1 ≤ r+s+s) w
  have v : -J a b r + -J a b (r+s+s) ≤ 2*(-J a b (r+s))+0 := by
    apply le_of_tendsto_of_tendsto (x.add z) ((y.const_mul 2).add (error_limit hk j))
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [← add_div,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (midpoint l h (by linarith) (d i) (m i) (k i) (b₀ i))
      (sq_nonneg _)
  linarith

#print axioms J_midpoint
end
end Passive.Monic
