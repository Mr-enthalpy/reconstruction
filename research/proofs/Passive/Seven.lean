import Passive.Ensemble
import Passive.LagBounds

namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M N : Table} {e v : ℝ}

def certificate (M : Table) (v : ℝ) :=
  (1-2*v)*(band M 1-v*band M 0)-phi v*(band M 0-phi v*anchor M)

def curvature (u v : ℝ) := (1-2*v)*(1-v-u)+phi v

theorem factor (u v : ℝ) :
    (1-2*v)*(u*phi u-v*phi u)-phi v*(phi u-phi v) =
      (u-v)^2 * curvature u v := by
  unfold curvature phi
  ring

theorem curvature_range {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1/4)
    (hv : 0 ≤ v ∧ v ≤ 1/4) : 1/4 ≤ curvature u v ∧ curvature u v ≤ 1 := by
  unfold curvature phi
  have l := mul_le_mul (by linarith [hv.2] : 1/2 ≤ 1-2*v)
    (by linarith [hv.2,hu.2] : 1/2 ≤ 1-v-u) (by norm_num) (by linarith [hv.2])
  have r := mul_le_of_le_one_left (by linarith [hu.2,hv.2] : 0 ≤ 1-v-u)
    (by linarith [hv.1] : 1-2*v ≤ 1)
  constructor <;> nlinarith [hu.1,hv.1,hv.2]

theorem seven (h : Ensemble n M w z x) (hn : 7 ≤ n) (hv : 0 ≤ v ∧ v ≤ 1/4) :
    3/16 * spread w x v ≤ certificate M v ∧ certificate M v ≤ spread w x v := by
  have id : certificate M v = ∑ a, w a*(x a-v)^2*((1-(z a)^2)*curvature (x a) v) := by
    rw [certificate,h.a (by omega),h.b (by omega),h.b (by omega)]
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold phi curvature
    unfold phi
    ring
  rw [id,spread,mul_sum]
  constructor
  · apply sum_le_sum
    intro a _
    have g := gap (h.support a)
    have t := curvature_range (h.power a) hv
    rw [mul_comm (3/16:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.weight _) (sq_nonneg _))
    linarith [mul_le_mul g.1 t.1 (by norm_num) (by linarith [g.1])]
  · apply sum_le_sum
    intro a _
    have g := gap (h.support a)
    have t := curvature_range (h.power a) hv
    apply mul_le_of_le_one_right (mul_nonneg (h.weight _) (sq_nonneg _))
    exact (mul_le_of_le_one_left (by linarith [t.1]) g.2).trans t.2

theorem Close.band_err (c : Close n M N e) {i : ℕ} (b : i+5 < n) :
    |band M i - band N i| ≤ 12*e := by
  have a := abs_le.mp (c.q (i := i) (r := 0) (by omega))
  have d := abs_le.mp (c.q (i := i) (r := 2) (by omega))
  have f := abs_le.mp (c.q (i := i+1) (r := 0) (by omega))
  unfold band
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Close.anchor_err (c : Close n M N e) (hn : 2 ≤ n) :
    |anchor M - anchor N| ≤ 2*e := by
  have u := abs_le.mp (c 0 0 le_rfl (by omega))
  have t := abs_le.mp (c 1 1 le_rfl (by omega))
  unfold anchor
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Close.test_err (c : Close n M N e) (hn : 6 ≤ n) (hv : 0 ≤ v ∧ v ≤ 1/4) :
    |(band M 0 - phi v*anchor M)-(band N 0 - phi v*anchor N)| ≤ 13*e := by
  rw [show band M 0 - phi v*anchor M-(band N 0 - phi v*anchor N) =
    (band M 0-band N 0)-phi v*(anchor M-anchor N) by ring]
  refine (abs_sub ..).trans ?_
  have a := c.anchor_err (by omega)
  have b := phi_bound hv
  rw [abs_mul,abs_of_nonneg b.1]
  linarith [c.band_err (i := 0) (by omega),mul_le_mul b.2 a (abs_nonneg _) (by norm_num),
    c.nonneg (by omega)]

theorem Close.certificate_err (c : Close n M N e) (hn : 7 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ 1/4) :
    |certificate M v - certificate N v| ≤ 19*e := by
  let d := fun X => band X 0 - phi v*anchor X
  have f : certificate M v - certificate N v =
      (1-2*v)*((band M 1-band N 1)-v*(band M 0-band N 0)) - phi v*(d M-d N) := by
    unfold certificate d
    ring
  rw [f]
  refine (abs_sub ..).trans ?_
  have b := phi_bound hv
  have t := abs_sub (band M 1-band N 1) (v*(band M 0-band N 0))
  rw [abs_mul,abs_of_nonneg hv.1] at t
  have s := mul_le_mul hv.2 (c.band_err (i := 0) (by omega)) (abs_nonneg _) (by norm_num)
  have q := mul_le_mul b.2 (c.test_err (by omega) hv) (abs_nonneg _) (by norm_num)
  have m := mul_le_of_le_one_left
    (abs_nonneg ((band M 1-band N 1)-v*(band M 0-band N 0))) (by linarith [hv.1] : 1-2*v ≤ 1)
  rw [abs_mul,abs_mul (phi v),abs_of_nonneg b.1,abs_of_nonneg (by linarith [hv.2] : 0 ≤ 1-2*v)]
  unfold d
  linarith [c.band_err (i := 1) (by omega),c.nonneg (by omega)]

#print axioms seven
#print axioms Close.certificate_err
end
end Passive.MomentSplit
