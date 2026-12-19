import Passive.MonicConcave
import Passive.ArcEnergy

namespace Passive.Monic
noncomputable section
open Charge Quantile Filter Topology
variable {a b r s : ℝ} {d k : ℕ → ℕ}

def J (a b r : ℝ) := r^2*F a b (1/r)

theorem size_limit (hk : Tendsto k atTop atTop)
    (g : Tendsto (fun i => (d i:ℝ)/(k i:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun i => ((d i+2:ℕ):ℝ)/(k i:ℝ)) atTop (𝓝 r) := by
  have z : Tendsto (fun i => 2/(k i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  simpa only [add_zero,← add_div,Nat.cast_add,Nat.cast_ofNat] using g.add z

theorem product_limit (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (e : ∀ i, k i ≤ d i+2) (p : 1 ≤ r)
    (g : Tendsto (fun i => (d i:ℝ)/(k i:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun i => top h (d i) (k i)/(k i:ℝ)^2) atTop (𝓝 (-J a b r)) := by
  have w := size_limit hk g
  have t := zero_lt_one.trans_le p
  have q : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 (1/r)) := by
    simpa only [inv_div,mass,one_div] using w.inv₀ t.ne'
  have y := equation6_arc l h u (tendsto_atTop_mono e hk) (Eventually.of_forall e)
    (by positivity) ((div_le_one t).mpr p) q
  have j := (w.pow 2).mul y
  rw [mul_neg] at j
  apply j.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  dsimp only [top]
  field_simp

theorem error_limit (hk : Tendsto k atTop atTop)
    (g : Tendsto (fun i => (d i:ℝ)/(k i:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun i => 2*((d i+2:ℕ):ℝ)*Real.log 2/(k i:ℝ)^2) atTop (𝓝 0) := by
  have j := (((size_limit hk g).const_mul 2).mul_const (Real.log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk)
  apply j.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  field_simp

#print axioms product_limit
#print axioms error_limit
end
end Passive.Monic
