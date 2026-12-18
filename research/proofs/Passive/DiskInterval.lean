import Passive.DiskSeparation

namespace Passive.DiskWindow
noncomputable section
open Sensor Leak Long Set
variable {a b c t u : ℝ}

theorem order (hc : 0 ≤ c) (cu : c < 1) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ratio c t < ratio c u ↔ t < u := by
  rw [ratio,ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
  have p : 0 < 1-c^2 := by nlinarith
  rw [show t < u ↔ (1-c^2)*t < (1-c^2)*u from (mul_lt_mul_iff_right₀ p).symm]
  constructor <;> intro h <;> linarith

theorem onto (hc : 0 ≤ c) (cu : c < 1) (lo : 0 ≤ a) (ab : a < b) :
    (ratio c) '' Icc a b = Icc (ratio c a) (ratio c b) := by
  have m : MonotoneOn (ratio c) (Icc a b) := by
    intro x hx y hy e
    exact le_of_not_gt fun g => e.not_gt ((order hc cu (lo.trans hy.1) (lo.trans hx.1)).mp g)
  have h : ContinuousOn (ratio c) (Icc a b) := by
    apply ContinuousOn.div (by fun_prop : ContinuousOn (fun t => c+t) _) (by fun_prop)
    intro t ht
    have := lo.trans ht.1
    exact ne_of_gt (by positivity : 0 < 1+c*t)
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc ab.le h)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨m (left_mem_Icc.mpr ab.le) hx hx.1,m hx (right_mem_Icc.mpr ab.le) hx.2⟩

theorem interval (hc : 0 ≤ c) (cu : c < 1) (lo : 0 ≤ a) (ab : a < b)
    (k d : ℕ) : readout a b c k d = Long.W (ratio c a) (ratio c b) k (d+1) := by
  have g := onto hc cu lo ab
  unfold readout Long.W width
  congr 1
  ext r
  constructor
  · rintro ⟨hr,A,h⟩
    refine ⟨hr,A,fun ⟨u,hu⟩ => ?_⟩
    have hp : u ∈ ratio c '' Icc a b := by rw [g]; exact hu
    obtain ⟨t,ht,rfl⟩ := hp
    exact h ⟨t,ht⟩
  · rintro ⟨hr,A,h⟩
    exact ⟨hr,A,fun t => h ⟨ratio c t,by unfold Ratios; rw [← g]; exact mem_image_of_mem _ t.property⟩⟩

#print axioms order
#print axioms interval
end
end Passive.DiskWindow
