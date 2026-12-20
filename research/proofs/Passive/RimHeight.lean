import Passive.SweepClosed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The height on the contact arc. Its first variation cancels exactly. -/
namespace Passive.Sweep
noncomputable section
open Real Filter Set Topology
variable {t u : ℝ}

def wall (t u : ℝ) := log ((1+t+√(distSq t u))/2) + (weight u t-1)/2 * log ((u+1)/2)
def speed (t u : ℝ) := t*(1+t)/(√(distSq t u))^3

theorem base_wall (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (h : u ≤ 1) :
    base u t + (weight u t-1)*log 2 = 2*wall t u := by
  have p := dist_pos ht hi h
  have q := sqrt_pos.mpr p
  have a : 0 < u+1 := by linarith
  have g : 0 < 1+t+√(distSq t u) := by positivity
  have e : 1-radial u t = 2*√(distSq t u)/(1+t+√(distSq t u)) := by
    unfold radial
    field_simp
    ring
  rw [base,wall,e,log_div a.ne' (by norm_num),log_div (by positivity) g.ne',
    log_mul (by norm_num) q.ne',log_sqrt p.le,log_div g.ne' (by norm_num),
    log_div a.ne' (by norm_num),show log 4 = 2*log 2 by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num]
  ring

theorem wall_end (hi : t ≤ 1/4) : wall t 1 = 0 := by
  rw [wall,show distSq t 1 = (1-t)^2 by unfold distSq; ring,sqrt_sq (by linarith),
    show (1+t+(1-t))/2=1 by ring]
  norm_num

theorem root_deriv (ht : 0 ≤ t) (hi : t ≤ 1/4) (h : u ≤ 1) :
    HasDerivAt (fun v => √(distSq t v)) (-t/√(distSq t u)) u := by
  have a : HasDerivAt (distSq t) (-2*t) u := by
    convert (((hasDerivAt_id' u).const_mul (2*t)).const_sub 1).add_const (t^2) using 1
    ring
  convert a.sqrt (dist_pos ht hi h).ne' using 1
  ring

theorem weight_deriv (ht : 0 ≤ t) (hi : t ≤ 1/4) (h : u ≤ 1) :
    HasDerivAt (fun v => weight v t) (speed t u) u := by
  have q := sqrt_pos.mpr (dist_pos ht hi h)
  convert (hasDerivAt_const u (1+t)).div (root_deriv ht hi h) q.ne' using 1
  unfold speed
  field_simp
  ring

theorem wall_deriv (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (h : u ≤ 1) :
    HasDerivAt (wall t) (speed t u / 2 * log ((u+1)/2)) u := by
  have a : 0 < u+1 := by linarith
  have p := dist_pos ht hi h
  have q := sqrt_pos.mpr p
  have g : 0 < 1+t+√(distSq t u) := by positivity
  have j := (((root_deriv ht hi h).const_add (1+t)).div_const 2).log (by dsimp; positivity)
  have k := ((weight_deriv ht hi h).sub_const 1).div_const 2
  have z := (((hasDerivAt_id' u).add_const 1).div_const 2).log (by dsimp; positivity)
  convert j.add (k.mul z) using 1
  dsimp only
  rw [weight]
  field_simp
  have v := sq_sqrt p.le
  unfold distSq at *
  linear_combination v

theorem wall_mvt (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : 0 ≤ u) (h : u < 1) :
    ∃ z ∈ Ioo u 1, wall t u/(1-u)^2 =
      speed t z / 4 * (-log ((z+1)/2)/(1-z)) := by
  have a (x) (hx : x ∈ Icc u 1) := wall_deriv ht hi (by linarith [hx.1] : -1 < x) hx.2
  have d (x : ℝ) : HasDerivAt (fun v : ℝ => (1-v)^2) (-2*(1-x)) x := by
    convert ((hasDerivAt_id' x).const_sub 1).pow 2 using 1
    ring
  obtain ⟨z,hz,j⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (wall t)
    (fun x => speed t x / 2 * log ((x+1)/2)) h
    (fun x hx => (a x hx).continuousAt.continuousWithinAt)
    (fun x hx => a x (Ioo_subset_Icc_self hx)) _ _ (fun x _ =>
      (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨z,hz,?_⟩
  have g := sub_pos.mpr h
  have v := sub_pos.mpr hz.2
  rw [wall_end hi] at j
  field_simp
  linarith

theorem log_ratio (l : 0 ≤ u) (h : u < 1) :
    1/2 ≤ -log ((u+1)/2)/(1-u) ∧ -log ((u+1)/2)/(1-u) ≤ 1/(u+1) := by
  have p : 0 < (u+1)/2 := by positivity
  have a := log_le_sub_one_of_pos p
  have b := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,inv_div] at b
  rw [le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  exact ⟨by linarith,b.trans (le_of_eq (by field_simp; ring))⟩

theorem speed_bounds (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : 0 ≤ u) (h : u ≤ 1) :
    0 ≤ speed t u ∧ speed t u ≤ 1 := by
  have a := (denom ht hi (⟨u,by linarith,h⟩ : Param)).1
  have b : 3/4 ≤ √(distSq t u) := by linarith
  have c : 0 < √(distSq t u) := by linarith
  rw [speed,div_le_one (by positivity)]
  exact ⟨by positivity,by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) b 3]⟩

theorem wall_bounds (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : 0 ≤ u) (h : u < 1) :
    0 ≤ wall t u/(1-u)^2 ∧ wall t u/(1-u)^2 ≤ 1 := by
  obtain ⟨z,hz,j⟩ := wall_mvt ht hi l h
  have p := l.trans hz.1.le
  have a := speed_bounds ht hi p hz.2.le
  have b := log_ratio p hz.2
  rw [j]
  exact ⟨mul_nonneg (by linarith) (by linarith),
    (mul_le_of_le_one_right (by linarith : 0 ≤ speed t z/4)
      (b.2.trans ((div_le_one (by positivity)).mpr (by linarith)))).trans (by linarith)⟩

theorem wall_limit (ht : 0 ≤ t) (hi : t ≤ 1/4) {x : ℕ → ℝ}
    (l : ∀ i, 0 ≤ x i) (h : ∀ i, x i < 1) (r : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun i => wall t (x i)/(1-x i)^2) atTop (𝓝 (speed t 1 / 8)) := by
  choose z hz j using fun i => wall_mvt ht hi (l i) (h i)
  have a := tendsto_of_tendsto_of_tendsto_of_le_of_le r tendsto_const_nhds
    (fun i => (hz i).1.le) (fun i => (hz i).2.le)
  have b := fun i => log_ratio ((l i).trans (hz i).1.le) (hz i).2
  have g : Tendsto (fun i => 1/(z i+1)) atTop (𝓝 (1/2:ℝ)) := by
    convert tendsto_const_nhds.div (a.add_const 1) (by norm_num : (1:ℝ)+1 ≠ 0) using 2
    norm_num
  have y := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun i => (b i).1) (fun i => (b i).2)
  have f : ContinuousAt (speed t) 1 := by
    unfold speed
    have m : Continuous (distSq t) := by unfold distSq; fun_prop
    exact continuousAt_const.div (m.sqrt.continuousAt.pow 3)
      (pow_ne_zero _ (sqrt_pos.mpr (dist_pos ht hi le_rfl)).ne')
  simp_rw [j]
  convert ((f.tendsto.comp a).div_const 4).mul y using 2
  ring

#print axioms wall_limit
#print axioms base_wall
#print axioms wall_deriv
end
end Passive.Sweep
