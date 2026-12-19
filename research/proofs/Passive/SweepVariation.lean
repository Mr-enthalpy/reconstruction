import Passive.SweepSlope

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory

theorem centered {f g w H : Phase → ℝ} {c C : ℝ}
    (cf : Continuous f) (cg : Continuous g) (cw : Continuous w) (ch : Continuous H)
    (eq : (∫ x, f x ∂angles) = ∫ x, g x ∂angles)
    (bound : ∀ x, |w x - c| ≤ C) (dif : ∀ x, |f x-g x| ≤ H x) :
    |(∫ x, w x * f x ∂angles) - ∫ x, w x * g x ∂angles| ≤ C * ∫ x, H x ∂angles := by
  have e : ((∫ x, w x * f x ∂angles) - ∫ x, w x * g x ∂angles) =
      ∫ x, (w x-c)*(f x-g x) ∂angles := by
    simp_rw [sub_mul,mul_sub]
    rw [integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),
      integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),
      integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),
      integral_const_mul,integral_const_mul,eq]
    ring
  rw [e,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (int _ (by fun_prop)) (int _ (by fun_prop))
  intro x
  dsimp only
  rw [abs_mul]
  exact mul_le_mul (bound x) (dif x) (abs_nonneg _) ((abs_nonneg _).trans (bound x))

namespace Band
variable (E : Band) {u v : Param}

theorem variation (h : u ≤ v) (x y : Phase) :
    |entry E.K v x y - entry E.K u x y| ≤ 4/5 * (E.R (v,x)-E.R (u,x)) := by
  let f := fun z => E.retained ((v,x),z)
  let g := fun z => E.retained ((u,x),z)
  let w := fun z => E.β (z,y)
  let d := E.R (v,x)-E.R (u,x)
  let H := fun z => 2*d - (f z - g z)
  have r := E.retained_cont
  have b := E.cβ
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have ch : Continuous H := by unfold H; fun_prop
  have eq : (∫ z, f z ∂angles) = ∫ z, g z ∂angles :=
    (E.retained_mass _).trans (E.retained_mass _).symm
  have dif (z : Phase) : |f z-g z| ≤ H z := by
    have a := free_mono (E.t_lo x) (E.t_hi x) (cos_le_one z.val) h
    have j : 0 ≤ d := by
      unfold d R
      have m := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from h)) (E.t_lo x)
      linarith [(slope (E.t_lo x) (E.t_hi x) h).1]
    have k : f z - g z ≤ d := by
      unfold f g retained kept d R
      linarith
    unfold H
    rw [abs_le]
    constructor <;> linarith
  have bd (z : Phase) : |w z - 1| ≤ 2/5 :=
    (density E.lo E.ab E.hi (unit_phase z.val)).1 y
  have i : (∫ z, H z ∂angles) = 2*d := by
    unfold H
    rw [integral_sub (integrable_const _) (int _ (by fun_prop)),
      integral_sub (int _ cf) (int _ cg),eq]
    simp
  have t := centered cf cg cw ch eq bd dif
  rw [i] at t
  change |(∫ z, f z*w z ∂angles) - ∫ z, g z*w z ∂angles| ≤ 4/5*d
  simp_rw [mul_comm (f _) (w _),mul_comm (g _) (w _)]
  linarith

#print axioms variation
end Band
end
end Passive.Sweep
