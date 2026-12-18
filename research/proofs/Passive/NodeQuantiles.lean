import Passive.NodeCDF

namespace Passive.Nodes
noncomputable section
open MeasureTheory Set Filter Topology
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}

def quantile (μ : Measure ℝ) (p : ℝ) := sInf {x | p ≤ μ.real (Iic x)}

def supported (μ : Measure ℝ) (x : ℝ) := ∀ y < x, 0 < μ.real (Ioc y x)

theorem quantile_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    μ.real (Iio (quantile μ p)) ≤ p ∧ p ≤ μ.real (Iic (quantile μ p)) ∧
    supported μ (quantile μ p) := by
  let s := {x | p ≤ μ.real (Iic x)}
  let x := quantile μ p
  have full : μ.real univ = 1 := by simp [measureReal_def]
  have top : Tendsto (fun t => μ.real (Iic t)) atTop (𝓝 1) := by
    rw [← full]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Iic_atTop μ)
  have bot : Tendsto (fun t => μ.real (Ici t)) atBot (𝓝 1) := by
    rw [← full]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Ici_atBot μ)
  have ne : s.Nonempty := (top.eventually_const_lt hu).exists.imp fun _ h => h.le
  have bd : BddBelow s := by
    obtain ⟨a,ha⟩ := (bot.eventually_const_lt (show 1-p < 1 by linarith)).exists
    have e : μ.real (Iio a) < p := by
      rw [← compl_Ici,measureReal_compl measurableSet_Ici,full]
      linarith
    refine ⟨a,fun y hy => le_of_not_gt fun h => ?_⟩
    exact e.not_ge (le_trans hy (measureReal_mono (Iic_subset_Iio.mpr h)))
  have left (y) (h : y < x) : μ.real (Iic y) < p :=
    lt_of_not_ge fun g => h.not_ge (csInf_le bd g)
  have right : p ≤ μ.real (Iic x) := by
    obtain ⟨u,mono,gt,lim⟩ := exists_seq_strictAnti_tendsto x
    have e : (⋂ i, Iic (u i)) = Iic x := by
      ext y
      rw [mem_iInter]
      exact ⟨fun h => ge_of_tendsto' lim h,fun h i => le_trans h (gt i).le⟩
    have t := tendsto_measure_iInter_atTop (μ := μ) (s := fun i => Iic (u i))
      (fun _ => measurableSet_Iic.nullMeasurableSet)
      (fun _ _ h => Iic_subset_Iic.mpr (mono.antitone h)) ⟨0,measure_ne_top _ _⟩
    rw [e] at t
    apply ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp t)
    intro i
    obtain ⟨y,hy,lt⟩ := exists_lt_of_csInf_lt ne (gt i)
    exact le_trans hy (measureReal_mono (Iic_subset_Iic.mpr lt.le))
  refine ⟨?_,right,?_⟩
  · obtain ⟨u,mono,lt,lim⟩ := exists_seq_strictMono_tendsto x
    have e : (⋃ i, Iic (u i)) = Iio x := by
      ext y
      rw [mem_iUnion]
      exact ⟨fun ⟨i,h⟩ => lt_of_le_of_lt h (lt i),
        fun h => (lim.eventually_const_lt h).exists.imp fun _ g => g.le⟩
    have t := tendsto_measure_iUnion_atTop (μ := μ) (s := fun i => Iic (u i))
      (fun _ _ h => Iic_subset_Iic.mpr (mono.monotone h))
    rw [e] at t
    exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp t)
      (fun i => (left _ (lt i)).le)
  · intro y hy
    rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hy.le) measurableSet_Iic]
    exact sub_pos.mpr ((left _ hy).trans_le right)

def mid (μ : Measure ℝ) (n : ℕ) (i : Fin n) := quantile μ (((i.val:ℝ)+1/2)/n)

theorem constructed (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    Midpoints μ (mid μ n) ∧ ∀ i, supported μ (mid μ n i) := by
  have h (i : Fin n) : (n:ℝ)*μ.real (Iio (mid μ n i)) ≤ (i.val:ℝ)+1/2 ∧
      (i.val:ℝ)+1/2 ≤ (n:ℝ)*μ.real (Iic (mid μ n i)) ∧ supported μ (mid μ n i) := by
    have p : (0:ℝ) < n := by exact_mod_cast i.pos
    have l : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    obtain ⟨a,b,c⟩ := quantile_spec μ (p := ((i.val:ℝ)+1/2)/n) (by positivity)
      ((div_lt_one p).mpr (by linarith))
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ p).mp a,
      by rw [mul_comm]; exact (div_le_iff₀ p).mp b,c⟩
  exact ⟨fun i => ⟨(h i).1,(h i).2.1⟩,fun i => (h i).2.2⟩

#print axioms quantile_spec
#print axioms constructed
end
end Passive.Nodes
