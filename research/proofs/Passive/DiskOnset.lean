import Passive.DiskSlope
import Passive.DiskThreshold

namespace Passive.Ellipse.Segment
noncomputable section
open Charge Long Set
variable (I : Segment 0) (hi : I.b ≤ 1/4) {t s : ℝ}
include hi

theorem after_onset (u : t ≤ 1) (q : 1 < t*I.rim.threshold) : I.rim.V < Q I.a I.b t := by
  let x := 1/I.rim.threshold
  have a := I.rim.threshold_gt I.small_radius
  have p : 0 < I.rim.threshold := by linarith
  have l : 0 < x := by unfold x; positivity
  have r : x < t := (div_lt_iff₀ p).mpr q
  have e := I.mass_attain l.le (r.trans_le u) (div_mul_cancel₀ 1 p.ne').le
  obtain ⟨y,b,c⟩ := exists_between r
  have h := l.trans b
  have j := c.trans_le u
  have g := (I.disk_lower h.le j.le).lt_of_ne (Ne.symm (mt (I.mass_iff h j).mp
    (not_le.mpr ((div_lt_iff₀ p).mp b))))
  let H := fun z => F I.a I.b z - z^2*I.rim.V
  let D := fun z => 2*z*Q I.a I.b z - 2*z*I.rim.V
  have d (z) (hz : z ∈ Icc x y) : HasDerivAt H (D z) z := by
    have w : HasDerivAt (fun s : ℝ => s^2*I.rim.V) (2*z*I.rim.V) z := by
      simpa using ((hasDerivAt_id' z).pow 2).mul_const I.rim.V
    exact (I.disk_deriv hi (l.trans_le hz.1) (hz.2.trans_lt j)).sub w
  obtain ⟨z,hz,f⟩ := exists_hasDerivAt_eq_slope H D b
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => d z (Ioo_subset_Icc_self hz))
  have v : 0 < D z := by
    rw [f]
    apply div_pos _ (sub_pos.mpr b)
    unfold H
    rw [e,sub_self,sub_zero]
    exact sub_pos.mpr g
  have z0 := l.trans hz.1
  have m := ordered I.low.left I.ab hi z0 (hz.2.trans c) u
  exact lt_of_lt_of_le (lt_of_mul_lt_mul_left (sub_pos.mp v)
    (show 0 ≤ 2*z by positivity)) m

theorem exact_onset (l : 0 ≤ t) (u : t ≤ 1) :
    Q I.a I.b t = I.rim.V ↔ t*I.rim.threshold ≤ 1 := by
  constructor
  · intro e
    by_contra! h
    exact (I.after_onset hi u h).ne e.symm
  intro h
  rcases l.eq_or_lt with e|p
  · rw [← e]; exact I.disk_zero hi
  have v : t < 1 := u.lt_of_ne (by
    intro e; rw [e,one_mul] at h
    exact (I.rim.threshold_gt I.small_radius).not_ge h)
  exact I.disk_flat hi p v h

#print axioms after_onset
#print axioms exact_onset
end
end Passive.Ellipse.Segment
