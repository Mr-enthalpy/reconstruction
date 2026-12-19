import Passive.DiskMass
import Passive.Platform

namespace Passive.Ellipse.Segment
noncomputable section
open Charge Long Filter Topology Set
variable (I : Segment 0) (hi : I.b ≤ 1/4) {t : ℝ}
include hi

theorem disk_deriv (l : 0 < t) (u : t < 1) :
    HasDerivAt (F I.a I.b) (2*t*Q I.a I.b t) t := by
  have hk : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  obtain ⟨d,h,r⟩ := realize hk l u.le
  have a := (equation7_arc I.low.left I.ab hi
    (tendsto_atTop_mono (fun i => (h i).le) hk) l u r).1
  rw [at_inner _ _ l u,Charge.exponent,mul_div_cancel₀ _ (by positivity : (2:ℝ)*t ≠ 0)]
  exact a.hasDerivAt

theorem disk_flat (l : 0 < t) (u : t < 1) (q : t*I.rim.threshold ≤ 1) :
    Q I.a I.b t = I.rim.V := by
  have m : IsLocalMin (F I.a I.b - (fun s : ℝ => s^2*I.rim.V)) t := by
    filter_upwards [Icc_mem_nhds l u] with s hs
    simp only [Pi.sub_apply,I.mass_attain l.le u q,sub_self]
    exact sub_nonneg.mpr (I.disk_lower hs.1 hs.2)
  have p : HasDerivAt (fun s : ℝ => s^2*I.rim.V) (2*t*I.rim.V) t := by
    simpa using ((hasDerivAt_id' t).pow 2).mul_const I.rim.V
  exact mul_left_cancel₀ (by positivity : 2*t ≠ 0)
    (sub_eq_zero.mp (m.hasDerivAt_eq_zero ((I.disk_deriv hi l u).sub p)))

theorem disk_zero : Q I.a I.b 0 = I.rim.V := by
  obtain ⟨M,h⟩ := exists_cut I.a I.b
  have j := h.1
  let t := 1/(M:ℝ)
  have l : 0 < t := by unfold t; positivity
  have u : t ≤ 1/2 := by
    unfold t; gcongr
    exact_mod_cast (show 2 ≤ M by omega)
  have v : I.rim.threshold ≤ 2 := by
    rw [← I.rim.peak_formula I.small_radius I.rim.chosen_min]
    refine (I.rim.peak_range _).2.trans ?_
    change Rim.cayley I.b ≤ 2
    rw [Rim.cayley,div_le_iff₀ (by linarith : 0 < 1-I.b)]
    linarith
  rw [← flat I.low.left I.ab hi h l.le le_rfl]
  exact I.disk_flat hi l (by linarith) (by nlinarith)

#print axioms disk_zero
end
end Passive.Ellipse.Segment
