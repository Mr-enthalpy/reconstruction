import Passive.OvalPlateau
import Passive.OvalPivot

namespace Passive.Ellipse
noncomputable section
open Charge Quantile Filter Topology
variable {e t : ℝ} {d k : ℕ → ℕ}

namespace Segment
variable (I : Segment e)

def rate (n j : ℕ) := -Real.log (Oval.spectrum n I.ab e j)/(2*(j:ℝ))

theorem spectral_plateau (hn : Tendsto (fun i => d i+2) atTop atTop)
    (l : 0 < t) (u : t ≤ 1/2)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => I.rate (d i) (k i)) atTop (𝓝 (infimum I.oval)) := by
  have q : t < 1 := by linarith
  obtain ⟨c,g⟩ := equation7_oval I.low.left I.ab (by linarith [I.high.right])
    I.low.lo (by linarith [I.low.hi]) hn l q h
  have m : IsLocalMin (ovalF I.a I.b e - (fun s : ℝ => s^2*infimum I.oval)) t := by
    filter_upwards [Icc_mem_nhds l q] with s hs
    simp only [Pi.sub_apply,I.plateau l.le u,sub_self]
    exact sub_nonneg.mpr (I.floor hs.1 hs.2)
  have p : HasDerivAt (fun s : ℝ => s^2*infimum I.oval) (2*t*infimum I.oval) t := by
    simpa using ((hasDerivAt_id' t).pow 2).mul_const (infimum I.oval)
  have j := sub_eq_zero.mp (m.hasDerivAt_eq_zero (c.hasDerivAt.sub p))
  rw [j,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*t ≠ 0)] at g
  exact g

end Segment

namespace Family
variable (F : Family)

def delta (h : e ∈ Set.Icc (0:ℝ) (1/64)) (n j : ℕ) :=
  (F.segment h).rate n j -
    (F.segment (e := 0) (by constructor <;> norm_num)).rate n j

theorem spectral_change (p : e ∈ Set.Icc (0:ℝ) (1/64))
    (hn : Tendsto (fun i => d i+2) atTop atTop) (l : 0 < t) (u : t ≤ 1/2)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => F.delta p (d i) (k i)) atTop (𝓝 (F.value e - F.value 0)) := by
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/64) := by constructor <;> norm_num
  rw [value,dif_pos p,value,dif_pos z]
  exact ((F.segment p).spectral_plateau hn l u h).sub ((F.segment z).spectral_plateau hn l u h)

theorem spectral_sign (p : e ∈ Set.Icc (0:ℝ) (1/64)) (pe : 0 < e)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (l : 0 < t) (u : t ≤ 1/2)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    (F.pivot e + 12200*e^2 < F.l → ∀ᶠ i in atTop, F.delta p (d i) (k i) < 0) ∧
    (F.l < F.pivot e - 12200*e^2 → ∀ᶠ i in atTop, 0 < F.delta p (d i) (k i)) := by
  have a := F.uniform_sign pe p.2 (x := F.l) ⟨F.p,F.q⟩
  have eq : F.tune F.l = F := by simp [tune,min_eq_left F.q,max_eq_right F.p]
  rw [curve,eq] at a
  have j := F.spectral_change p hn l u h
  exact ⟨fun b => j.eventually_lt_const (a.1 b),fun b => j.eventually_const_lt (a.2 b)⟩

theorem spectral_critical (p : e ∈ Set.Icc (0:ℝ) (1/64)) (pe : 0 < e)
    (c : F.l = Threshold.critical F.a F.b) (small : 12000*e ≤ F.g)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (l : 0 < t) (u : t ≤ 1/2)
    (h : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, F.delta p (d i) (k i) < -(e^2*F.g)/4 := by
  obtain ⟨a,b,_⟩ := F.critical_order p c small
  exact (F.spectral_change p hn l u h).eventually_lt_const
    (by linarith [mul_pos (pow_pos pe 2) a])

end Family
#print axioms Segment.spectral_plateau
#print axioms Family.spectral_change
#print axioms Family.spectral_sign
#print axioms Family.spectral_critical
end
end Passive.Ellipse
