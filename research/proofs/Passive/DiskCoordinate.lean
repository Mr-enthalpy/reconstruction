import Passive.DiskAGM
import Passive.OvalDilate

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set

def height (x : ℝ) := log (cayley x)

theorem height_rate {z : ℝ} (l : 0 ≤ z) (u : z ≤ 1/4) :
    HasDerivAt height (2/(1-z^2)) z := by
  have a : 0 < 1+z := by linarith
  have b : 0 < 1-z := by linarith
  have c : 0 < 1-z^2 := by nlinarith
  have h := (((hasDerivAt_id' z).const_add 1).div ((hasDerivAt_id' z).const_sub 1) b.ne').log
    (div_pos a b).ne'
  convert h using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem height_step {x y : ℝ} (p : 0 ≤ x) (h : x ≤ y) (q : y ≤ 1/4) :
    2*(y-x) ≤ height y-height x ∧ height y-height x ≤ 32/15*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  have g (z) (hz : z ∈ Icc x y) := height_rate (p.trans hz.1) (hz.2.trans q)
  obtain ⟨z,hz,j⟩ := exists_hasDerivAt_eq_slope height (fun w => 2/(1-w^2)) h
    (fun z hz => (g z hz).continuousAt.continuousWithinAt)
    (fun z hz => g z (Ioo_subset_Icc_self hz))
  have t : 0 ≤ z := p.trans hz.1.le
  have u : z ≤ 1/4 := hz.2.le.trans q
  have m : 0 < 1-z^2 := by nlinarith
  rw [← le_div_iff₀ (sub_pos.mpr h),← div_le_iff₀ (sub_pos.mpr h),← j,
    le_div_iff₀ m,div_le_iff₀ m]
  constructor <;> nlinarith

theorem height_bounds {x y : ℝ} (a : x ∈ Icc (0:ℝ) (1/4)) (b : y ∈ Icc (0:ℝ) (1/4)) :
    2*|x-y| ≤ |height x-height y| ∧ |height x-height y| ≤ 32/15*|x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨l,u⟩ := height_step a.1 h b.2
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (by linarith : height x-height y ≤ 0)]
    constructor <;> linarith
  · obtain ⟨l,u⟩ := height_step b.1 h a.2
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith : 0 ≤ height x-height y)]
    exact ⟨l,u⟩

variable (I J : Rim)

theorem length_eq : height I.b-height I.a = height I.R := by
  have a : Box I.a := ⟨I.lo,I.ab.le.trans I.hi⟩
  have b : Box I.b := ⟨I.lo.trans I.ab.le,I.hi⟩
  rw [height,height,height,R,cayley_radius a b I.ab.le,log_div
    (zero_lt_one.trans_le (cayley_one b)).ne' (zero_lt_one.trans_le (cayley_one a)).ne']

theorem radius_gap (p : I.b ≤ 1/4) (q : J.b ≤ 1/4) :
    |height I.R-height J.R| ≤ 8/15*|I.V-J.V| := by
  have i : I.R ≤ 1/4 := (radius_range I.lo I.ab.le I.hi).2.trans p
  have j : J.R ≤ 1/4 := (radius_range J.lo J.ab.le J.hi).2.trans q
  have d : |I.R-J.R| ≤ |I.V-J.V| * (1/4) := by
    rcases le_total I.R J.R with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (relative h).trans (mul_le_mul (le_abs_self _) j J.pos.le (abs_nonneg _))
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm I.V]
      exact (relative h).trans (mul_le_mul (le_abs_self _) i I.pos.le (abs_nonneg _))
  linarith [(height_bounds ⟨I.pos.le,i⟩ ⟨J.pos.le,j⟩).2]

#print axioms height_bounds
#print axioms radius_gap
end
end Passive.Ellipse.Rim
