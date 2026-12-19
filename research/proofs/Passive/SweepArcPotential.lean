import Passive.SweepInner

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Arc
variable {u x t : ℝ}

theorem outer_field (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (g : u < x) (hx : x ≤ 1) :
    log (distSq t x) + projectedLog u t x = base u t - gap (weight u t) (depth u x) := by
  obtain ⟨a,b⟩ := radial_bound ht hi l.le (g.le.trans hx)
  have hr := real_norm a b
  have m : (∫ z, testLog x (point (-1) u z.val) ∂angles) =
      log ((u+1)/4/shrink (depth u x)) := by
    simpa [series,den] using outside_integral l g (r := 0) le_rfl zero_lt_one
  have c : Continuous (fun z : Phase => series (radial u t) z.val) :=
    (series_cont hr).comp continuous_subtype_val
  have i : Integrable (fun z : Phase => testLog x (point (-1) u z.val)) angles := by
    obtain ⟨j,k,_⟩ := depth_range l g
    obtain ⟨p,q⟩ := shrink_range j k
    simp_rw [outside l g]
    exact int _ (continuous_const.add (den_log_cont (real_norm p.le q)))
  unfold projectedLog
  simp_rw [sub_mul]
  rw [integral_sub (i.const_mul _) (product_int c i),integral_const_mul,m,
    outside_integral l g a b]
  linarith [exterior_gap ht hi l g hx]

theorem point_covers {a b : ℝ} (ab : a < b) (l : a ≤ x) (h : x ≤ b) :
    ∃ y, x = point a b y := by
  let c := (2*x-a-b)/(b-a)
  have p := sub_pos.mpr ab
  have v : -1 ≤ c := (le_div_iff₀ p).mpr (by linarith)
  have w : c ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  refine ⟨arccos c,?_⟩
  rw [point,cos_arccos v w]
  unfold c
  field_simp
  ring

theorem arc_field (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (hu : u ≤ 1)
    (lx : -1 ≤ x) (hx : x ≤ 1) :
    log (distSq t x) + projectedLog u t x ≤ base u t ∧
    (x ≤ u → log (distSq t x) + projectedLog u t x = base u t) := by
  rcases le_or_gt x u with e|e
  · obtain ⟨y,rfl⟩ := point_covers l lx e
    have v := inner_field ht hi l hu y
    exact ⟨v.le,fun _ => v⟩
  rw [outer_field ht hi l e hx]
  have a : 1 ≤ weight u t := (range_weight ht hi (⟨u,l.le,hu⟩ : Param)).1
  exact ⟨sub_le_self _ (gap_pos a (sqrt_nonneg _) (depth_limit ht hi l e hx)),
    fun m => False.elim (not_le.mpr e m)⟩

#print axioms outer_field
#print axioms arc_field
end
end Passive.Sweep
