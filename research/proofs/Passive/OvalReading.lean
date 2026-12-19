import Passive.OvalRisk

namespace Passive.Ellipse
noncomputable section
open Sensor Filter Topology Real Rates
variable {e t γ q : ℝ} {k d : ℕ → ℕ} {ε : ℕ → ℝ}

namespace Segment
variable (I : Segment e)

def exponent (t : ℝ) := deriv (Charge.ovalF I.a I.b e) t / (2*t)

theorem interior_width (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (l : 0 < t) (u : t < 1)
    (j : Tendsto (fun i => Quantile.mass (d i+2) (k i)) atTop (𝓝 t)) :
    Rate k (fun i => I.normalWidth (k i) (d i+2)) (exp (-I.exponent t)) := by
  obtain ⟨v,p,r⟩ := Arc.ratio_bound hp l j
  have g := (Charge.equation7_oval I.low.left I.ab (by linarith [I.high.right])
    I.low.lo (by linarith [I.low.hi]) (tendsto_atTop_mono (fun i => (hd i).le) hk) l u j).2
  apply I.normal_rate hk
  apply Rates.spectrum hk hp (fun _ => Oval.pos_spectrum _ _ _ _) g
    (by norm_num : (0:ℝ) < 1/4) p
  intro i
  have a := I.width_bounds (hd i)
  refine ⟨by linarith [a.1],a.2.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (r i) (sqrt_nonneg _)

end Segment

namespace Family
variable (F : Family) (h : e ∈ Set.Icc (0:ℝ) (1/64))

def index (e : ℝ) (d k : ℕ) (ε : ℝ) := -log (F.reading e d k ε)/(k:ℝ)

theorem reading_limit (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2)
    (w : Rate k (fun i => (F.segment h).normalWidth (k i) (d i+2)) (exp (-q))) :
    Tendsto (fun i => F.index e (d i) (k i) 0) atTop (𝓝 q) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.index e (d i) (k i) (ε i)) atTop (𝓝 (min q γ))) := by
  have pos : 0 ≤ q := by
    apply neg_nonpos.mp
    apply exp_le_one_iff.mp
    apply le_of_tendsto w
    filter_upwards with i
    exact rpow_le_one ((F.segment h).normal_pos (hd i)).le
      (Leak.below (Leak.feasible _ _)) (by positivity)
  constructor
  · have no : Rate k (fun _ => 0) 0 := by
      unfold Rate
      convert (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))) using 1
      funext i
      exact Real.zero_rpow (by have := hp i; positivity)
    have a := F.transfer h hk w (fun _ => le_rfl) no
    rw [max_eq_left (exp_pos _).le,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr pos))] at a
    exact logarithm a (fun i => F.reading_pos h (hd i) le_rfl)
  · intro η p g hg l
    exact clipped_exponent (F.transfer h hk w (fun i => (p i).le) (Rates.noise p l))
      (fun i => F.reading_pos h (hd i) (p i).le) pos hg

theorem interior (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (l : 0 < t) (u : t < 1)
    (j : Tendsto (fun i => Quantile.mass (d i+2) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => F.index e (d i) (k i) 0) atTop (𝓝 ((F.segment h).exponent t)) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.index e (d i) (k i) (ε i)) atTop (𝓝 (min ((F.segment h).exponent t) γ))) :=
  F.reading_limit h hk hp hd ((F.segment h).interior_width hk hp hd l u j)

include h in
theorem plateau_index (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k) :
    Tendsto (fun i => F.index e (d i) (k i) 0) atTop (𝓝 (F.value e)) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.index e (d i) (k i) (ε i)) atTop (𝓝 (min (F.value e) γ))) := by
  rw [value,dif_pos h]
  exact F.reading_limit h hk hp hd ((F.segment h).plateau_normal hk hp hd j)

#print axioms interior
#print axioms plateau_index
end Family
end
end Passive.Ellipse
