import Passive.OvalZero

namespace Passive.Ellipse.Family
noncomputable section
open Threshold Set
variable (F : Family) {e x : ℝ}

theorem root_location (h : F.Small e) (r : F.Root e x) : 0 < x ∧ x < F.star := by
  obtain ⟨l,u⟩ := F.brackets h
  have d : F.curve e F.star < 0 := by linarith [mul_pos (pow_pos h.1 2) F.drift]
  have m := (F.anti ⟨h.1.le,h.2.1⟩ h.1).antitoneOn
  constructor
  · by_contra! a
    linarith [m r.1 ⟨le_rfl,zero_le_one⟩ a,r.2]
  · by_contra! a
    linarith [m F.star_mem r.1 a,r.2]

theorem flat (hp : 0 < e) (h : e ∈ Icc (0:ℝ) (1/64)) (z : F.value e = F.value 0) :
    |F.f| ≤ 2301*e ∧ |F.f+e*F.g| ≤ 5858*e^2 := by
  have d : |change e F.l F.a F.b| ≤ 3649*e^3 := by
    rcases le_total 0 (change e F.l F.a F.b) with a|a
    · rw [abs_of_nonneg a]; linarith [F.decreases h a]
    · rw [abs_of_nonpos a]; linarith [F.increases h a]
  obtain ⟨w,j,k⟩ := change_exp F.lo F.ab F.hi h.1 h.2 F.p F.q
  have l : |w| ≤ 2209 := by
    linarith [abs_nonneg (firstChange F.l F.a F.b),abs_nonneg (secondChange F.l F.a F.b),
      abs_nonneg (0:ℝ)]
  have v := F.linear_error h
  have t := (abs_sub_le (e*F.f) (change e F.l F.a F.b) 0).trans
    (add_le_add (by rw [abs_sub_comm]; exact v : |e*F.f-change e F.l F.a F.b| ≤ 2209*e^2)
      (by simpa only [sub_zero] using d))
  rw [sub_zero,abs_mul,abs_of_nonneg h.1] at t
  have m : e*(F.f+e*F.g) = change e F.l F.a F.b-e^3*w := by rw [j]; unfold f g; ring
  have a := (abs_sub _ _).trans (add_le_add d (le_refl |e^3*w|))
  rw [← m,abs_mul,abs_of_nonneg h.1,abs_mul,abs_of_nonneg (pow_nonneg h.1 3)] at a
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right h.2 (sq_nonneg e),sq_nonneg e]
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left l (pow_nonneg h.1 3)]

theorem g_shift (hx : x ∈ Icc (0:ℝ) 1) (xs : x < F.star) :
    |secondChange x F.a F.b-F.G| ≤ F.K*(F.star-x) := by
  let a := F.a
  let b := F.b
  let u := -3*(a^2+a*b+b^2)+a*b*(x+F.star+3*a*b-a^2-b^2)
  have eq : secondChange x F.a F.b-F.G = (b-a)*(x-F.star)*u := by
    unfold G secondChange W speed u a b
    ring
  have lo : 0 ≤ a := F.lo
  have hi : b ≤ 1/4 := F.hi
  have ab : a < b := F.ab
  have z := mul_nonneg lo (lo.trans ab.le)
  have k : a*b ≤ 1/16 := by nlinarith
  have t : -1 ≤ x+F.star+3*a*b-a^2-b^2 ∧ x+F.star+3*a*b-a^2-b^2 ≤ 3 := by
    constructor <;> nlinarith [hx.1,hx.2,F.star_range.1,F.star_range.2]
  have m : |u| ≤ 1+a*b := by
    unfold u
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left t.1 z,mul_le_mul_of_nonneg_left t.2 z]
  rw [eq,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr ab),abs_sub_comm x,abs_of_pos (sub_pos.mpr xs)]
  exact (mul_le_mul_of_nonneg_left m (mul_nonneg (sub_nonneg.mpr ab.le)
    (sub_nonneg.mpr xs.le))).trans_eq (by change _ = (b-a)*(1+a*b)*(F.star-x); ring)

theorem shift (h : F.Small e) (r : F.Root e x) :
    |F.K*(F.star-x)-e*F.G| ≤ 8159*e^2 := by
  have p := h.1
  have m : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,h.2.1⟩
  have z : (F.tune x).value e = (F.tune x).value 0 := by
    rw [show (F.tune x).value 0 = F.value 0 by rw [zero,zero]; rfl]
    exact sub_eq_zero.mp r.2
  obtain ⟨u,v⟩ := (F.tune x).flat p m z
  have eq : (F.tune x).f = -(F.K*(F.star-x)) := by
    rw [f,F.tuned r.1]
    change F.K*(x-F.star) = _
    ring
  rw [eq,abs_neg] at u
  rw [eq,g,F.tuned r.1] at v
  have w := (F.g_shift r.1 (F.root_location h r).2).trans ((le_abs_self _).trans u)
  have l := mul_le_mul_of_nonneg_left w p.le
  rw [← abs_of_pos p,← abs_mul] at l
  simp only [abs_of_pos p] at l
  change |-(F.K*(F.star-x))+e*secondChange x F.a F.b| ≤ _ at v
  rw [abs_le] at v l ⊢
  constructor <;> linarith

theorem finite_threshold (h : F.Small e) :
    ∃! x, F.Root e x ∧ 0 < x ∧ x < F.star ∧
      |x-(F.star-e*F.G/F.K)| ≤ 8159*e^2/F.K ∧
      ∀ y ∈ Icc (0:ℝ) 1, (y < x → 0 < F.curve e y) ∧ (x < y → F.curve e y < 0) := by
  obtain ⟨x,r,j⟩ := F.unique_root h
  obtain ⟨l,u⟩ := F.root_location h r
  refine ⟨x,⟨r,l,u,?_,?_⟩,fun y t => j y t.1⟩
  · rw [le_div_iff₀ F.gain,← abs_of_pos F.gain,← abs_mul,abs_of_pos F.gain]
    rw [show (x-(F.star-e*F.G/F.K))*F.K = -(F.K*(F.star-x)-e*F.G) by
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ F.gain.ne']; ring,abs_neg]
    exact F.shift h r
  intro y hy
  have anti := F.anti ⟨h.1.le,h.2.1⟩ h.1
  exact ⟨fun t => r.2.symm.trans_lt (anti hy r.1 t),fun t => (anti r.1 hy t).trans_eq r.2⟩

#print axioms shift
#print axioms finite_threshold
#print axioms root_location
#print axioms flat
#print axioms g_shift
end
end Passive.Ellipse.Family
