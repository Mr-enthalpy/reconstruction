import Passive.OvalFilter

namespace Passive.Ellipse.Segment
noncomputable section
open Leak Filter Topology Real Rates
variable {e q t : ℝ} (I : Segment e) {d k : ℕ → ℕ}

def normalWidth (k n : ℕ) := width k (fun s : I.X => ray n e (-s.val))

theorem comparison (k n : ℕ) :
    63/130*I.traceWidth k n ≤ I.normalWidth k n ∧
    I.normalWidth k n ≤ 130/63*I.traceWidth k n := by
  have h := Leak.compose (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
    (Oval.diff_bounds n I.low.lo I.low.hi) (Oval.weight_bounds n I.low.lo I.low.hi)
  have b := Leak.compare (by norm_num) (by norm_num) h k (fun s : I.X => ray n e (-s.val))
  simp only [Oval.filter_ray] at b
  unfold normalWidth traceWidth traceVec
  constructor <;> linarith [b.1,b.2]

theorem normal_rate (hk : Tendsto k atTop atTop)
    (g : Rate k (fun i => I.traceWidth (k i) (d i+2)) q) :
    Rate k (fun i => I.normalWidth (k i) (d i+2)) q :=
  Rates.compare hk g (fun _ => I.width_nn _ _) (by norm_num : (0:ℝ) < 63/130)
    (by norm_num : (0:ℝ) < 130/63) (fun _ => I.comparison _ _)

def plateauWindow (d k : ℕ → ℕ) :=
  (∀ᶠ i in atTop, 2*k i ≤ d i) ∨
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      Tendsto (fun i => Quantile.mass (d i+2) (k i)) atTop (𝓝 t)

theorem plateau_normal (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (h : plateauWindow d k) :
    Rate k (fun i => I.normalWidth (k i) (d i+2)) (exp (-infimum I.oval)) := by
  apply I.normal_rate hk
  rcases h with g|⟨t,l,u,g⟩
  · exact I.uniform_width hk hp g
  · exact I.positive_width hk hp hd l u g

theorem normal_pos {j n : ℕ} (hj : j < n+2) : 0 < I.normalWidth j (n+2) := by
  have p := div_pos (sqrt_pos.mpr (Oval.pos_spectrum n I.ab e j)) (by norm_num : (0:ℝ) < 4)
  exact (mul_pos (by norm_num : (0:ℝ) < 63/130)
    (p.trans_le (I.width_bounds hj).1)).trans_le (I.comparison _ _).1

theorem plateau_nonnegative : 0 ≤ infimum I.oval := by
  let k := fun i : ℕ => i+1
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have h := I.fixed_width hk (fun i => Nat.succ_pos _) (le_refl 2)
  apply neg_nonpos.mp
  apply exp_le_one_iff.mp
  apply le_of_tendsto h
  filter_upwards with i
  exact rpow_le_one (I.width_nn _ _) (Leak.below (Leak.feasible _ _)) (by positivity)

#print axioms comparison
#print axioms plateau_normal
#print axioms normal_pos
#print axioms plateau_nonnegative
end
end Passive.Ellipse.Segment
