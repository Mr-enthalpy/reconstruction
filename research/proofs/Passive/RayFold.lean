import Passive.LandenClosed

/-! Folding the full real hyperbolic interval, including radii above one half. -/
namespace Passive.Ray
noncomputable section
open Real Set Period
variable {r s t x y : ℝ}

def rho (x y : ℝ) := |(x-y)/(1-y*x)|

structure Step (r s : ℝ) : Prop where
  p : 0 < r
  q : r < 1
  a : 0 < s
  b : s < 1
  eq : r*(1+s^2) = 2*s

theorem step_exists (p : 0 < r) (q : r < 1) : ∃ s, Step r s := by
  let w := √(1-r^2)
  have u : 0 < w := sqrt_pos.mpr (by nlinarith)
  have v : w^2 = 1-r^2 := sq_sqrt (by nlinarith)
  refine ⟨r/(1+w),p,q,by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  field_simp
  nlinarith [congrArg (fun x => r*x) v]

theorem Step.double (h : Step r s) : ratio (s^2) = 2*ratio r := by
  obtain ⟨p,q,a,b,e⟩ := h
  have g : cross (s^2) = r := by
    rw [cross,sqrt_sq a.le,div_eq_iff (by positivity)]
    exact e.symm
  have j : comp (s^2) = √(1-r^2) := by
    have c := (comp_bounds (pow_pos a 2) (by nlinarith)).1
    have d := dual (pow_pos a 2)
    rw [g] at d
    rw [show 1-r^2 = comp (s^2)^2 by linarith,sqrt_sq c.le]
  rw [ratio,g,j,quad p,ratio,complement p q]
  have m : 0 < 1+r := by positivity
  have l : 0 < √(1-r^2) := sqrt_pos.mpr (by nlinarith)
  have u := (P_bounds l (sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩)).1
  have v : 0 < Period.P 1 (√(1-r^2)) := by linarith [pi_pos]
  field_simp

def recenter (s x : ℝ) := (x-s)/(1-s*x)
def undo (s t : ℝ) := (t+s)/(1+s*t)

theorem Step.forward (h : Step r s) (u : x ∈ Icc 0 r) :
    recenter s x ∈ Icc (-s) s := by
  obtain ⟨p,q,a,b,e⟩ := h
  obtain ⟨l,k⟩ := u
  have w : 0 < 1-s*x := by nlinarith
  rw [mem_Icc,recenter,le_div_iff₀ w,div_le_iff₀ w]
  constructor <;> nlinarith [mul_nonneg l (show 0 ≤ 1-s^2 by nlinarith),
    mul_le_mul_of_nonneg_right k (sq_nonneg s)]

theorem Step.reverse (h : Step r s) (u : t ∈ Icc (-s) s) :
    undo s t ∈ Icc 0 r ∧ recenter s (undo s t) = t := by
  obtain ⟨p,q,a,b,e⟩ := h
  obtain ⟨l,k⟩ := u
  have w : 0 < 1+s*t := by nlinarith
  have v : 0 < 1-r*s := by nlinarith
  have z : undo s t ≤ r := by
    rw [undo,div_le_iff₀ w]
    nlinarith [mul_le_mul_of_nonneg_right k v.le]
  have m : 0 ≤ undo s t := div_nonneg (by linarith) w.le
  refine ⟨⟨m,z⟩,?_⟩
  have o : 0 < 1-s*undo s t := by nlinarith
  rw [recenter,div_eq_iff o.ne']
  have g : undo s t*(1+s*t) = t+s := div_mul_cancel₀ _ w.ne'
  linarith

theorem Step.isometry (h : Step r s) (u : x ∈ Icc 0 r) (v : y ∈ Icc 0 r) :
    rho (recenter s x) (recenter s y) = rho x y := by
  obtain ⟨p,q,a,b,e⟩ := h
  obtain ⟨l,k⟩ := u
  obtain ⟨m,j⟩ := v
  have w : 0 < 1-s*x := by nlinarith
  have z : 0 < 1-s*y := by nlinarith
  have o : 0 < 1-y*x := by nlinarith
  have f : 0 < 1-recenter s y*recenter s x := by
    unfold recenter
    rw [sub_pos,div_mul_div_comm,div_lt_one (mul_pos z w)]
    nlinarith [mul_pos (show 0 < 1-s^2 by nlinarith) o]
  unfold rho
  congr 1
  rw [div_eq_div_iff f.ne' o.ne']
  unfold recenter
  rw [div_sub_div _ _ w.ne' z.ne',div_mul_div_comm,one_sub_div (mul_ne_zero z.ne' w.ne'),
    mul_comm (1-s*y),div_mul_eq_mul_div,← mul_div_assoc,div_left_inj' (mul_ne_zero w.ne' z.ne')]
  ring

theorem fold_pair (x y : ℝ) : rho x y * rho (-x) y = rho (x^2) (y^2) := by
  unfold rho
  rw [← abs_mul,div_mul_div_comm,show (x-y)*(-x-y) = -(x^2-y^2) by ring,
    show (1-y*x)*(1-y*(-x)) = 1-y^2*x^2 by ring,neg_div,abs_neg]

#print axioms Step.double
#print axioms Step.isometry
end
end Passive.Ray
