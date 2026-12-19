import Passive.SweepClip

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc Filter Topology
variable {x u t : ℝ}

theorem free_cont (ht : 0 ≤ t) (hi : t ≤ 1/4) (u : ℝ) :
    Continuous (fun y : Phase => free u t (cos y.val)) := by
  unfold free
  have d : Continuous (fun y : Phase => distSq t (cos y.val)) := by unfold distSq; fun_prop
  have e : Continuous (fun y : Phase => edge u (cos y.val)) := by unfold edge; fun_prop
  exact ((continuous_const (y := weight u t * (2*t))).div d
    (fun y => (dist_pos ht hi (cos_le_one y.val)).ne')).mul e

theorem free_log (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (hu : u ≤ 1) (lx : -1 ≤ x) :
    (∫ y, free u t (cos y.val) * testLog x (cos y.val) ∂angles) = projectedLog u t x := by
  obtain ⟨a,b⟩ := circle_test lx
  obtain ⟨c,d⟩ := point_test l lx
  have i := clip_tend (f := fun y : Phase => cos y.val) (by fun_prop) (free_cont ht hi u) a b
  obtain ⟨p,q⟩ := radial_bound ht hi l.le hu
  have m := series_cont (real_norm p q)
  have j := clip_tend (f := fun y : Phase => point (-1) u y.val)
    (w := fun y => weight u t - series (radial u t) y.val)
    (by unfold point; fun_prop) (by fun_prop) c d
  apply tendsto_nhds_unique i (j.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  have k : 0 < e := he
  have g : Continuous (clip e x) :=
    Continuous.log (by fun_prop : Continuous (fun z => max |x-z| e))
      (fun z => (k.trans_le (le_max_right _ _)).ne')
  simpa only [mul_comm] using (free_test ht hi l.le hu (clip e x) g).symm

def pairLog (x : ℝ) (y : Phase) := log 2 + testLog x (cos y.val)

theorem pair_int (l : -1 ≤ x) : Integrable (pairLog x) angles :=
  (integrable_const _).add (circle_test l).2

theorem pair_zero (l : -1 ≤ x) (h : x ≤ 1) : (∫ y, pairLog x y ∂angles) = 0 := by
  obtain ⟨z,rfl⟩ := point_covers (by norm_num : (-1:ℝ) < 1) l h
  have e (y) : point (-1) 1 y = cos y := by unfold point; ring
  have m := line_integral (by norm_num : (-1:ℝ) < 1) (r := 0) (by simp) z
  simp only [series,den,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,add_zero,div_one,
    Complex.one_re,one_mul,norm_one,log_one,lineLog,e] at m
  unfold pairLog
  rw [integral_add (integrable_const _) (circle_test l).2]
  simp only [testLog,e,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,m]
  rw [show ((1:ℝ)- -1)/4 = 2⁻¹ by norm_num,log_inv,add_neg_cancel]

#print axioms free_log
#print axioms pair_zero
end
end Passive.Sweep
