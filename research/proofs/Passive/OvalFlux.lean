import Passive.OvalScale

namespace Passive.Ellipse.Family
noncomputable section
open Real Threshold Set
variable (F : Family) {e x y : ℝ}

def tune (x : ℝ) : Family :=
  {F with l := max 0 (min x 1), p := le_max_left .., q := max_le zero_le_one (min_le_right ..)}

theorem tuned (h : x ∈ Icc (0:ℝ) 1) : (F.tune x).l = x :=
  (max_eq_right (le_min h.1 zero_le_one)).trans (min_eq_left h.2)

def curve (e x : ℝ) := (F.tune x).value e - F.value 0

theorem slope_bounds (h : e ∈ Icc (0:ℝ) (1/64))
    (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (xy : x ≤ y) :
    e*(y-x)/4 ≤ F.curve e x - F.curve e y ∧
    F.curve e x - F.curve e y ≤ 3*e*(y-x) := by
  let c := (1+x*e)/(1+y*e)
  have u : 1 ≤ 1+y*e := le_add_of_nonneg_right (mul_nonneg b.1 h.1)
  have v : 1+y*e ≤ 2 := by linarith [mul_le_of_le_one_left h.1 b.2,h.2]
  have j : 0 < 1+y*e := by linarith
  have p : 1/2 ≤ c := (le_div_iff₀ j).mpr (by linarith [mul_nonneg a.1 h.1])
  have q : c ≤ 1 := (div_le_one j).mpr (by linarith [mul_le_mul_of_nonneg_right xy h.1])
  have eq (t : ℝ) : flux e (F.tune x).l t = c*flux e (F.tune y).l t := by
    rw [flux,flux,F.tuned a,F.tuned b,← mul_assoc,show c*(1+y*e)=1+x*e from div_mul_cancel₀ _ j.ne']
  obtain ⟨l,r⟩ := Segment.scale ((F.tune x).segment h) ((F.tune y).segment h) p q (eq F.a) (eq F.b)
  have k : (1-c)*(1+y*e) = e*(y-x) := by
    rw [sub_mul,show c*(1+y*e)=1+x*e from div_mul_cancel₀ _ j.ne']
    ring
  have m := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q)
  have n := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr q)
  unfold curve
  simp only [value,dif_pos h,sub_sub_sub_cancel_right]
  constructor <;> linarith

theorem anti (h : e ∈ Icc (0:ℝ) (1/64)) (p : 0 < e) :
    StrictAntiOn (F.curve e) (Icc 0 1) := by
  intro x hx y hy xy
  have m := (F.slope_bounds h hx hy xy.le).1
  linarith [mul_pos p (sub_pos.mpr xy)]

theorem curve_continuous (h : e ∈ Icc (0:ℝ) (1/64)) :
    ContinuousOn (F.curve e) (Icc 0 1) := by
  apply Metric.continuousOn_iff.mpr
  intro x hx ε he
  refine ⟨ε,he,?_⟩
  intro y hy d
  rw [Real.dist_eq,abs_lt] at d ⊢
  have m {s t : ℝ} (a : s ∈ Icc (0:ℝ) 1) (b : t ∈ Icc (0:ℝ) 1) (l : s ≤ t) :
      0 ≤ F.curve e s-F.curve e t ∧ F.curve e s-F.curve e t ≤ t-s := by
    obtain ⟨i,j⟩ := F.slope_bounds h a b l
    exact ⟨by linarith [mul_nonneg h.1 (sub_nonneg.mpr l)],
      by linarith [mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr l)]⟩
  rcases le_total x y with r|r
  · constructor <;> linarith [m hx hy r]
  · constructor <;> linarith [m hy hx r]

#print axioms slope_bounds
#print axioms anti
#print axioms curve_continuous
end
end Passive.Ellipse.Family
