import Passive.Contact
import Passive.PeakLimit

namespace Passive.Charge
noncomputable section
open Filter Topology MeasureTheory Real Quantile Sensor Rates Arc
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (x y : C(X, ℂ)) {t B : ℝ}

theorem uniform_floor (ht : 0 ≤ t) (hu : t ≤ 1) (lt : B < minimum x y t) :
    ∃ m, ∀ᶠ s in 𝓝 t, ∀ p, B < cost x y s m p := by
  letI : CompactSpace (ProbabilityMeasure X) := weak_compact
  have no : ¬ feasible x y t B := fun h => lt.not_ge (optimal x y h)
  rw [simultaneous x y ht hu] at no
  obtain ⟨m,hm⟩ := not_forall.mp no
  let A := {z : ℝ × Laws X | B < cost x y z.1 m z.2}
  have op : IsOpen A := isOpen_lt continuous_const (continuous_cost x y m)
  have subset : {t} ×ˢ (Set.univ : Set (Laws X)) ⊆ A := by
    rintro ⟨a,p⟩ ⟨ha,_⟩
    change a = t at ha
    subst a
    exact lt_of_not_ge (fun h => hm ⟨p,h⟩)
  obtain ⟨u,v,ou,_,tu,tv,prod⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ op subset
  refine ⟨m,?_⟩
  filter_upwards [ou.mem_nhds (tu (Set.mem_singleton t))] with s hs
  intro p
  exact prod (show (s,p) ∈ u ×ˢ v from ⟨hs,tv (Set.mem_univ p)⟩)

theorem floor_limit {n : ℕ → ℕ} {s f : ℕ → ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hn : Tendsto n atTop atTop)
    (r : Tendsto s atTop (𝓝 t))
    (emp : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ p, cost x y (s i) m p ≤ f i + m/(n i : ℝ))
    (lt : B < minimum x y t) : ∀ᶠ i in atTop, B < f i := by
  obtain ⟨a,ha,hb⟩ := exists_between lt
  obtain ⟨m,hm⟩ := uniform_floor x y ht hu hb
  have g : Tendsto (fun i => (m:ℝ)/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [emp m,r.eventually hm,g.eventually_lt_const (sub_pos.mpr ha)]
    with i hi hq he
  obtain ⟨p,hp⟩ := hi
  linarith [hq p]

def trialBound (x y : C(X, ℂ)) (s N z : ℝ) :=
  ∀ (p : Laws X) (u v w : ℝ),
    (∀ m, part x x m (p.1,p.1) ≤ u ∧ part x y m p ≤ v ∧ part y y m (p.2,p.2) ≤ w) →
    z ≤ mix s u v w - (s*u+(1-s)*w)/N

theorem energy_limit {n : ℕ → ℕ} {s f : ℕ → ℝ}
    (ht : 0 < t) (hu : t < 1) (hb : feasible x y t B)
    (hn : Tendsto n atTop atTop) (r : Tendsto s atTop (𝓝 t))
    (emp : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ p, cost x y (s i) m p ≤ f i + m/(n i : ℝ))
    (draw : ∀ᶠ i in atTop, trialBound x y (s i) (n i) (f i)) :
    Tendsto f atTop (𝓝 (minimum x y t)) := by
  refine tendsto_order.mpr ⟨fun _ h => floor_limit x y ht.le hu.le hn r emp h,?_⟩
  obtain ⟨p,u,v,w,e,h⟩ := witness x y ht hu hb
  have poly : Continuous (fun a : ℝ => mix a u v w) := by unfold mix; fun_prop
  have term : Continuous (fun a : ℝ => a*u+(1-a)*w) := by fun_prop
  have lim := ((poly.tendsto t).comp r).sub (((term.tendsto t).comp r).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn))
  rw [sub_zero,e] at lim
  intro a ha
  filter_upwards [draw,lim.eventually_lt_const ha] with i hi hi'
  exact (hi p u v w h).trans_lt hi'

theorem shift_energy {d k : ℕ → ℕ} {a b r : ℝ} {ε : ℕ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ht : 0 < t) (hu : t < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
    (finite : ∀ s : ℝ, 0 < s → s < 1 → ∃ B, feasible x y s B)
    (emp : ∀ (n j m : ℕ), 2 ≤ n → j ≤ n → ∃ p,
      cost x y (mass n j) m p ≤ -(log (peak a b n j)/(n:ℝ)^2) + m/(n:ℝ))
    (draw : ∀ (n j : ℕ), 2 ≤ n → j ≤ n →
      trialBound x y (mass n j) n (-(log (peak a b n j)/(n:ℝ)^2)))
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    ∃ D, HasDerivAt (minimum x y) D t ∧
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(D/(2*t)))) r)) := by
  obtain ⟨_,hf⟩ := finite t ht hu
  obtain ⟨D,C,hc,trial⟩ := contact x y ht hu hf
  refine ⟨D,shift_peak_limit lo ab hi hk hp hd ht hu ratio ?_ hc trial he er⟩
  intro j s hs hs' hj
  have hn := tendsto_atTop_mono (fun i => (hd i).le) hk
  have good : ∀ᶠ i in atTop, j i ≤ d i+2 := by
    filter_upwards [hj.eventually_lt_const hs'] with i hi'
    have p := (div_lt_one (by positivity : 0 < ((d i+2:ℕ):ℝ))).mp hi'
    exact_mod_cast p.le
  obtain ⟨_,h⟩ := finite s hs hs'
  have lim := energy_limit x y (f := fun i => -(log (peak a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2))
    hs hs' h hn hj (fun m => good.mono fun _ g => emp _ _ m (by omega) g)
    (good.mono fun _ g => draw _ _ (by omega) g)
  simpa only [neg_neg] using lim.neg

#print axioms energy_limit
#print axioms shift_energy
end
end Passive.Charge
