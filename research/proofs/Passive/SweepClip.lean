import Passive.SweepArcPotential

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc Filter Topology
variable {x u : ℝ}

def clip (d x t : ℝ) := log (max |x-t| d)

theorem clip_tend {f w : Phase → ℝ} (cf : Continuous f) (cw : Continuous w)
    (pos : ∀ᵐ y ∂angles, 0 < |x-f y|)
    (itg : Integrable (fun y => testLog x (f y)) angles) :
    Tendsto (fun d => ∫ y, w y * clip d x (f y) ∂angles) (𝓝[>] 0)
      (𝓝 (∫ y, w y * testLog x (f y) ∂angles)) := by
  have ev : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |w y| * |testLog x (f y)|) ?_ ?_ (product_int cw.abs itg.abs) ?_
  · exact Eventually.of_forall fun d =>
      (by unfold clip; fun_prop : Measurable (fun y => w y * clip d x (f y))).aestronglyMeasurable
  · filter_upwards [ev] with d hd
    filter_upwards [pos] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold clip testLog
    rcases le_total d |x-f y| with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h,abs_of_nonpos (log_nonpos hd.1.le hd.2.le),
      abs_of_nonpos (log_nonpos hy.le (h.trans hd.2.le))]
    exact neg_le_neg (log_le_log hy h)
  · filter_upwards [pos] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hy)] with d hd
    dsimp only [clip,testLog]
    rw [max_eq_left (le_of_lt hd)]

theorem point_test {a b : ℝ} (ab : a < b) (l : a ≤ x) :
    (∀ᵐ y ∂angles, 0 < |x-point a b y.val|) ∧
    Integrable (fun y => testLog x (point a b y.val)) angles := by
  rcases le_or_gt x b with h|h
  · obtain ⟨z,rfl⟩ := point_covers ab l h
    refine ⟨?_,line_int ab z⟩
    filter_upwards [(singular z).1] with y hy
    rw [den_circle,ray,ray,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hy
    apply abs_pos.mpr
    intro e
    have n : cos z - cos y.val ≠ 0 := by intro j; simp [j] at hy
    apply mul_ne_zero (show (b-a)/2 ≠ 0 by linarith) n
    unfold point at e
    linarith
  have p (y : Phase) : 0 < |x-point a b y.val| :=
    abs_pos.mpr (sub_ne_zero.mpr (lt_of_le_of_lt (inside ab _).2 h).ne')
  exact ⟨Eventually.of_forall p,int _ (Continuous.log
    (by unfold point; fun_prop : Continuous (fun y : Phase => |x-point a b y.val|))
    (fun y => (p y).ne'))⟩

theorem circle_test (l : -1 ≤ x) :
    (∀ᵐ y ∂angles, 0 < |x-cos y.val|) ∧ Integrable (fun y => testLog x (cos y.val)) angles := by
  have e (y) : point (-1) 1 y = cos y := by unfold point; ring
  simpa only [e] using point_test (by norm_num : (-1:ℝ) < 1) l

#print axioms clip_tend
#print axioms point_test
end
end Passive.Sweep
