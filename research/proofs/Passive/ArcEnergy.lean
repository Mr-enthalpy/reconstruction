import Passive.FiniteArc

namespace Passive.Charge
noncomputable section
open MeasureTheory Real Finset Filter Topology Quantile Arc
variable {a b t : ℝ}

def F (a b : ℝ) := minimum (arcX a b) arcY

theorem mutual_bound (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (p : Laws Angle) (m : ℕ) :
    part (arcX a b) arcY m p ≤ -log (1/2) := by
  have g (z : Angle × Angle) : kernel (arcX a b) arcY m z ≤ -log (1/2) := by
    have left : ‖arcX a b z.1‖ ≤ 1/4 := by
      change ‖-(point a b z.1:ℂ)‖ ≤ _
      rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo.trans (inside ab _).1)]
      exact (inside ab _).2.trans hi
    have right : ‖arcY z.2‖ = 1 := by simp [arcY,unitCircle,Complex.norm_exp]
    apply neg_le_neg
    apply log_le_log (by norm_num)
    apply le_trans _ (le_max_right ..)
    rw [norm_sub_rev]
    exact le_trans (by linarith : (1:ℝ)/2 ≤ ‖arcY z.2‖ - ‖arcX a b z.1‖)
      (norm_sub_norm_le _ _)
  have h := integral_mono (μ := (p.1.prod p.2 : Measure (Angle × Angle)))
    ((kernel (arcX a b) arcY m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) (show _ ≤ fun _ => _ from g)
  simpa [measureReal_def,part] using h

theorem all_masses (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ (p : Laws Angle) (U V W : ℝ), mix t U V W = F a b t ∧
      ∀ m, part (arcX a b) (arcX a b) m (p.1,p.1) ≤ U ∧
        part (arcX a b) arcY m p ≤ V ∧ part arcY arcY m (p.2,p.2) ≤ W := by
  have bound := arc_finite lo ab hi t ht hu
  obtain ⟨p,h⟩ := attained _ _ ht hu bound
  obtain ⟨q,U,V,W,_,g⟩ := witness _ _ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (arc_finite lo ab hi _ (by norm_num) (by norm_num))
  rcases ht.eq_or_lt with e|ht'
  · subst t
    refine ⟨(q.1,p.2),U,-log (1/2),F a b 0,by simp [mix],fun m =>
      ⟨(g m).1,mutual_bound lo ab hi _ m,?_⟩⟩
    simpa [F,cost,mix] using h m
  rcases hu.eq_or_lt with e|hu'
  · subst t
    refine ⟨(p.1,q.2),F a b 1,-log (1/2),W,by simp [mix],fun m =>
      ⟨?_,mutual_bound lo ab hi _ m,(g m).2.2⟩⟩
    simpa [F,cost,mix] using h m
  exact witness _ _ ht' hu' bound

theorem peak_law {d j : ℕ → ℕ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (r : Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t)) :
    Tendsto (fun i => log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 (-F a b t)) := by
  let f := fun i => -(log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
  suffices h : Tendsto f atTop (𝓝 (F a b t)) by simpa only [f,neg_neg] using h.neg
  refine tendsto_order.mpr ⟨fun _ h => floor_limit (arcX a b) arcY ht hu hn r
    (fun m => hj.mono fun _ g => empirical_arc ab _ _ m (by omega) g) h,?_⟩
  obtain ⟨p,u,v,w,e,h⟩ := all_masses lo ab hi ht hu
  have poly : Continuous (fun s : ℝ => mix s u v w) := by unfold mix; fun_prop
  have term : Continuous (fun s : ℝ => s*u+(1-s)*w) := by fun_prop
  have lim := ((poly.tendsto t).comp r).sub (((term.tendsto t).comp r).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn))
  rw [sub_zero,e] at lim
  intro c hc
  filter_upwards [hj,lim.eventually_lt_const hc] with i gi hi'
  exact (draw_arc a b _ _ (by omega) gi p u v w h).trans_lt hi'

theorem equation6_arc {d j : ℕ → ℕ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (r : Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t)) :
    Tendsto (fun i => (∑ l ∈ range (j i), log (row (d i) ab 0 l))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 (-F a b t)) :=
  equation6_peak ab hn hj (peak_law lo ab hi hn hj ht hu r)

#print axioms all_masses
#print axioms peak_law
#print axioms equation6_arc
end
end Passive.Charge
