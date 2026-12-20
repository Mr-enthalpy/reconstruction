import Passive.Toeplitz.ToeplitzAffine

namespace Passive.Toeplitz.Chart
noncomputable section
open Real Ray Set
variable {G : Gauge} (H : Chart G) {τ : ℝ} {k : ℕ}

structure Inner (H : Chart G) (k : ℕ) (τ : ℝ) where
  φ : ℂ → ℂ
  t : ℝ
  u : H.I → ℝ
  tp : 0 < t
  tq : t < 1
  lim : k*(t-H.r) ≤ H.r*(1-t^2)
  di : DifferentiableOn ℂ φ disk
  maps : MapsTo φ disk (closure (G.region τ))
  seg : ∀ i, u i ∈ Icc 0 t
  onto : ∀ x ∈ Ioo 0 t, ∃ i, u i = x
  axis : ∀ i, φ (u i) = H.z i

theorem inner (hn : 0 < k) (p : 0 < τ) (m : τ < 1)
    (c : H.b/(1-τ) ≤ H.c)
    (h : k*(H.y (H.b/(1-τ))-H.r) ≤ H.r*(1-H.r)/2) :
    Nonempty (Inner H k τ) := by
  let g (x : ℝ) := x/(1-τ)
  have pos := sub_pos.mpr m
  have inc : StrictMono g := fun _ _ e => div_lt_div_of_pos_right e pos
  have maps : MapsTo g H.I (Icc H.a H.c) := by
    intro x hx
    refine ⟨?_,(inc.monotone hx.2).trans c⟩
    apply le_trans (b := g H.a) _ (inc.monotone hx.1)
    rw [show g H.a = H.a/(1-τ) from rfl,le_div_iff₀ pos]
    nlinarith [H.pa]
  let w := H.y ∘ g
  have wc : ContinuousOn w H.I := H.cont.comp (by unfold g;fun_prop) maps
  have wi : StrictMonoOn w H.I := fun _ hu _ hv e => H.mono (maps hu) (maps hv) (inc e)
  have a : H.a ∈ H.I := left_mem_Icc.mpr H.ab.le
  have b : H.b ∈ H.I := right_mem_Icc.mpr H.ab.le
  let q := w H.a
  let v := w H.b
  have q0 : 0 ≤ q := (H.range _ (maps a)).1
  have qv : q < v := wi a b H.ab
  have v1 : v < 1 := (H.range _ (maps b)).2
  have q1 := qv.trans v1
  have t0 : 0 < align q v := div_pos (sub_pos.mpr qv) (sub_pos.mpr q1)
  have le := align_le q0 q1 v1.le
  let f (u : ℝ) := align q (w u)
  have fm : MonotoneOn f H.I := fun u hu y hv e => div_le_div_of_nonneg_right
    (by linarith [wi.monotoneOn hu hv e] : w u-q ≤ w y-q) (sub_pos.mpr q1).le
  have zero : f H.a = 0 := by simp [f,align,q]
  refine ⟨H.shrink τ q,align q v,fun i => f i.val,t0,le.trans_lt v1,
    scale_ok hn H.rp H.rq t0 le h,H.shrink_di q0 q1 τ,H.shrink_maps q0 q1 m,?_,?_,?_⟩
  · intro i
    exact ⟨zero ▸ fm a i.property i.property.1,fm i.property b i.property.2⟩
  · intro x hx
    have fc : ContinuousOn f H.I := (wc.sub continuousOn_const).div_const _
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc H.ab.le fc (show x ∈ Icc (f H.a) (f H.b)
      from ⟨by rw [zero];exact hx.1.le,hx.2.le⟩)
    exact ⟨⟨u,hu⟩,e⟩
  intro i
  change H.shrink τ q (align q (H.y (g i.val))) = H.z i
  rw [shrink,align_axis q1,H.lift _ (maps i.property),mul_neg,← Complex.ofReal_mul,
    show (1-τ)*g i.val = i.val from mul_div_cancel₀ _ pos.ne']
  rfl

#print axioms inner
end
end Passive.Toeplitz.Chart
