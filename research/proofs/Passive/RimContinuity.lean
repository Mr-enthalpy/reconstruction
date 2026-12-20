import Passive.RimIdentify

namespace Passive.Sweep.Band
noncomputable section
open Real Filter Topology Set MeasureTheory
variable (E : Band)

theorem offset_continuous : Continuous E.offset := by
  have r := E.retained_cont
  have q : Continuous (Function.uncurry E.q) := by
    apply cont angles (fun p : Param × Phase => fun x => E.retained ((p.1,x),p.2)*E.p (p.1,x))
    unfold Function.uncurry
    fun_prop
  have j := E.offset_cont
  apply cont angles (fun v y => E.q v y * log ‖E.interior y‖)
  exact q.mul (j.comp continuous_snd)

def smoothWall (p : Param × Phase) :=
  log ((1+E.t p.2+√(distSq (E.t p.2) p.1.val))/2) +
    (E.R p-1)/2 * log ((max p.1.val 0+1)/2)

theorem smooth_cont : Continuous E.smoothWall := by
  have b := E.ct
  have a := E.cR
  have g (p : Param × Phase) : 0 < 1+E.t p.2+√(distSq (E.t p.2) p.1.val) := by
    have := E.t_lo p.2
    positivity
  have m (p : Param × Phase) : 0 < max p.1.val 0+1 := by linarith [le_max_right p.1.val (0:ℝ)]
  unfold smoothWall distSq
  apply Continuous.add
  · exact Continuous.log (by fun_prop) fun p => (_root_.half_pos (g p)).ne'
  · exact Continuous.mul (by fun_prop) (Continuous.log (by fun_prop) fun p => (_root_.half_pos (m p)).ne')

theorem exponent_continuous {v : Param} (l : 0 < v.val) : ContinuousAt E.exponent v := by
  let f := fun v x => E.smoothWall (v,x) * E.p (v,x)
  have c := cont angles f (E.smooth_cont.mul E.p.continuous)
  apply (c.sub E.offset_continuous).continuousAt.congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds l)] with w hw
  change 0 < w.val at hw
  change (∫ x, f w x ∂angles) - E.offset w = E.level w - E.offset w
  rw [level,← integral_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [f]
  rw [E.level_wall w (by linarith),smoothWall,max_eq_left hw.le]
  rfl

theorem approximate_ratio {r : ℝ} (a : 1 < r) :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 r) ∧ ∀ i, 1 < x i ∧
      ∃ v : Param, E.ratio v = min (x i) (E.ratio rightEnd) ∧
      E.exponent v = Long.Q E.a E.b (1/x i) := by
  let k := fun i : ℕ => i+1
  let m := fun i => ⌊(r-1)*(k i:ℝ)⌋₊+1
  let x := fun i => ((k i:ℝ)+m i)/k i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have g := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have j := (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr a.le)).comp g
  have w : Tendsto (fun i => 1/(k i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  refine ⟨x,?_,?_⟩
  · have z := (j.add w).const_add 1
    rw [add_zero,add_sub_cancel] at z
    refine z.congr' (Eventually.of_forall fun i => ?_)
    have p : (k i:ℝ) ≠ 0 := by unfold k; positivity
    dsimp only [x,m,Function.comp_apply]
    rw [Nat.cast_add ⌊(r-1)*(k i:ℝ)⌋₊ 1,Nat.cast_one,add_div,div_self p,add_div]
  · intro i
    have p : 0 < k i := Nat.succ_pos _
    have q : 0 < m i := Nat.succ_pos _
    obtain ⟨s⟩ := E.match_exists p q
    refine ⟨?_,s.arc,s.mass p,s.identify_exponent p q⟩
    exact (one_lt_div (by positivity : (0:ℝ) < k i)).mpr
      (lt_add_of_pos_right _ (by positivity))

theorem exponent_value {v : Param} (l : 0 < v.val) :
    E.exponent v = Long.Q E.a E.b (1/E.ratio v) := by
  have j : 1 < E.ratio v := E.start.symm.trans_lt
    (E.increasing (show left < v from (by linarith : -1 < v.val)))
  obtain ⟨x,h,a⟩ := E.approximate_ratio j
  choose w g b using fun i => (a i).2
  have r : Tendsto w atTop (𝓝 v) := by
    apply (E.ratio_cont.isClosedEmbedding E.increasing.injective).tendsto_nhds_iff.mpr
    have z := h.min (tendsto_const_nhds (x := E.ratio rightEnd))
    rw [min_eq_left (E.increasing.monotone (show v ≤ rightEnd from v.property.2))] at z
    exact z.congr' (Eventually.of_forall fun i => (g i).symm)
  have p := zero_lt_one.trans j
  have m := Long.continuous_exponent E.lo E.ab E.hi (1/E.ratio v)
    (show 1/E.ratio v ∈ Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one p).mpr j.le⟩)
  have y : Tendsto (fun i => 1/x i) atTop (𝓝[Icc (0:ℝ) 1] (1/E.ratio v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div h p.ne',Eventually.of_forall fun i => ?_⟩
    have w := zero_lt_one.trans (a i).1
    exact ⟨by positivity,(div_le_one w).mpr (a i).1.le⟩
  exact tendsto_nhds_unique ((E.exponent_continuous l).tendsto.comp r)
    ((m.tendsto.comp y).congr' (Eventually.of_forall fun i => (b i).symm))

#print axioms exponent_value
#print axioms exponent_continuous
#print axioms approximate_ratio
end
end Passive.Sweep.Band
