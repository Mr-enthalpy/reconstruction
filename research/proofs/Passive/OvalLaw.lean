import Passive.OvalCharges
import Passive.ShiftLaw

namespace Passive.Charge
noncomputable section
open MeasureTheory Real Finset Filter Topology Quantile Arc
variable {a b t η : ℝ}

def ovalF (a b η : ℝ) := minimum (arcX a b) (Oval.outer η)

theorem oval_masses (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hl : 0 ≤ η) (he : η < 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ (p : Laws Angle) (U V W : ℝ), mix t U V W = ovalF a b η t ∧
      ∀ m, part (arcX a b) (arcX a b) m (p.1,p.1) ≤ U ∧
        part (arcX a b) (Oval.outer η) m p ≤ V ∧ part (Oval.outer η) (Oval.outer η) m (p.2,p.2) ≤ W := by
  obtain ⟨_,bound⟩ := Oval.finite lo ab hi hl he ht hu
  obtain ⟨p,h⟩ := attained _ _ ht hu bound
  obtain ⟨_,mid⟩ := Oval.finite lo ab hi hl he (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨q,U,V,W,_,g⟩ := witness _ _ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) mid
  rcases ht.eq_or_lt with e|ht'
  · subst t
    refine ⟨(q.1,p.2),U,-log ((1-η)*(1/2)),ovalF a b η 0,by simp [mix],fun m =>
      ⟨(g m).1,Oval.cross_bound lo ab hi hl he _ m,?_⟩⟩
    simpa [ovalF,cost,mix] using h m
  rcases hu.eq_or_lt with e|hu'
  · subst t
    refine ⟨(p.1,q.2),ovalF a b η 1,-log ((1-η)*(1/2)),W,by simp [mix],fun m =>
      ⟨?_,Oval.cross_bound lo ab hi hl he _ m,(g m).2.2⟩⟩
    simpa [ovalF,cost,mix] using h m
  exact witness _ _ ht' hu' bound

theorem oval_peak_law {d j : ℕ → ℕ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hl : 0 ≤ η) (he : η < 1)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (r : Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t)) :
    Tendsto (fun i => log (Oval.maximumProduct a b η (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 (-ovalF a b η t)) := by
  let f := fun i => -(log (Oval.maximumProduct a b η (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
  suffices h : Tendsto f atTop (𝓝 (ovalF a b η t)) by simpa only [f,neg_neg] using h.neg
  refine tendsto_order.mpr ⟨fun _ h => floor_limit (arcX a b) (Oval.outer η) ht hu hn r
    (fun m => hj.mono fun _ g => empirical_oval hl he.le ab _ _ m (by omega) g) h,?_⟩
  obtain ⟨p,u,v,w,e,h⟩ := oval_masses lo ab hi hl he ht hu
  have poly : Continuous (fun s : ℝ => mix s u v w) := by unfold mix; fun_prop
  have term : Continuous (fun s : ℝ => s*u+(1-s)*w) := by fun_prop
  have lim := ((poly.tendsto t).comp r).sub (((term.tendsto t).comp r).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn))
  rw [sub_zero,e] at lim
  intro c hc
  filter_upwards [hj,lim.eventually_lt_const hc] with i gi hi'
  exact (draw_oval a b η _ _ (by omega) gi p u v w h).trans_lt hi'

theorem equation6_oval {d j : ℕ → ℕ} (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hl : 0 ≤ η) (he : η < 1)
    (hn : Tendsto (fun i => d i+2) atTop atTop) (hj : ∀ᶠ i in atTop, j i ≤ d i+2)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (r : Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t)) :
    Tendsto (fun i => (∑ l ∈ range (j i), log (Oval.spectrum (d i) ab η l))/((d i+2:ℕ):ℝ)^2)
      atTop (𝓝 (-ovalF a b η t)) :=
  Oval.equation6_peak hl he.le ab hn hj (oval_peak_law lo ab hi hl he hn hj ht hu r)

variable {d k : ℕ → ℕ}

theorem equation7_oval (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hl : 0 ≤ η) (he : η < 1)
    (hn : Tendsto (fun i => d i+2) atTop atTop)
    (ht : 0 < t) (hu : t < 1)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t)) :
    DifferentiableAt ℝ (ovalF a b η) t ∧
    Tendsto (fun i => -log (Oval.spectrum (d i) ab η (k i)) / (2*(k i:ℝ))) atTop
      (𝓝 (deriv (ovalF a b η) t / (2*t))) := by
  obtain ⟨_,bound⟩ := Oval.finite lo ab hi hl he ht.le hu.le
  obtain ⟨D,C,hc,trial⟩ := contact _ _ ht hu bound
  have six : ∀ (j : ℕ → ℕ) (s : ℝ), 0 < s → s < 1 →
      Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 s) →
      Tendsto (fun i => (∑ l ∈ Finset.range (j i), log (Oval.spectrum (d i) ab η l))/((d i+2:ℕ):ℝ)^2)
        atTop (𝓝 (-ovalF a b η s)) := by
    intro j s hs hs' h
    apply equation6_oval lo ab hi hl he hn _ hs.le hs'.le h
    filter_upwards [h.eventually_lt_const hs'] with i g
    have p := (div_lt_one (by positivity : 0 < ((d i+2:ℕ):ℝ))).mp g
    exact_mod_cast p.le
  obtain ⟨der,lim⟩ := equation7 hn (fun i => Oval.pos_spectrum (d i) ab η)
    (fun i => Oval.sorted_spectrum (d i) ab η) six ht hu r hc trial
  exact ⟨der.differentiableAt,by rw [der.deriv]; exact lim⟩

#print axioms oval_masses
#print axioms equation6_oval
#print axioms equation7_oval
end
end Passive.Charge
