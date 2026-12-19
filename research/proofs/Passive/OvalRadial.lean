import Passive.OvalOrder

namespace Passive.Ellipse
noncomputable section
open Real Filter Topology
variable {e c s t v : ℝ}

theorem Range.shrink (a : Range e s) (p : 0 ≤ c) (q : c ≤ 1) : Range e (c*s) :=
  ⟨a.lo,a.hi,mul_nonneg p a.left,(mul_le_of_le_one_left a.left q).trans a.right⟩

theorem log_step {x y : ℝ} (a : 3/4 ≤ x) (b : 3/4 ≤ y) :
    |log x-log y| ≤ 4/3*|x-y| := by
  have f (u v : ℝ) (p : 3/4 ≤ u) (q : 3/4 ≤ v) : log u-log v ≤ 4/3*|u-v| := by
    have l : 0 < u := by linarith
    have h : 0 < v := by linarith
    rw [← log_div l.ne' h.ne']
    refine (log_le_sub_one_of_pos (div_pos l h)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ h]
    linarith [mul_le_mul_of_nonneg_left q (abs_nonneg (u-v)),le_abs_self (u-v)]
  have m := f y x b a
  rw [abs_sub_comm y x] at m
  exact abs_le.mpr ⟨by linarith,f _ _ a b⟩

theorem step (a : Range e s) (b : Range e t) (p : 0 ≤ c) (q : c ≤ 1)
    (l : 0 ≤ v) (u : v ≤ 1) :
    |log (block e (c*s) (c*t) v)-log (block e s t v)| ≤ v*(1-c)/3 := by
  apply (log_step (block_pos (a.shrink p q) (b.shrink p q) l u) (block_pos a b l u)).trans
  have y := a.lo
  have i := a.left
  have j := b.left
  have g : v*e ≤ 1/64 := (mul_le_of_le_one_left y u).trans a.hi
  have h : v^2*e^2 ≤ 1/64 := by rw [← mul_pow]; nlinarith [mul_nonneg l y]
  have m : |(1+v^2*e^2)*s*t-v*e*(s^2+t^2)| ≤ 1/8 := by
    have z : s*t ≤ 1/10 := (mul_le_mul a.right b.right j (by norm_num)).trans (by norm_num)
    have w : s^2+t^2 ≤ 1 := by nlinarith [a.right,b.right]
    rw [abs_le]
    constructor <;> linarith [mul_le_mul (add_le_add_right h 1) z (mul_nonneg i j)
      (by norm_num),mul_le_mul g w (by positivity) (by norm_num),mul_nonneg (mul_nonneg l y)
      (show 0 ≤ s^2+t^2 by positivity),mul_nonneg (show 0 ≤ 1+v^2*e^2 by positivity) (mul_nonneg i j)]
  rw [show block e (c*s) (c*t) v-block e s t v =
    v*(1-c)*(1+c)*((1+v^2*e^2)*s*t-v*e*(s^2+t^2)) by unfold block; ring,
    abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg l (sub_nonneg.mpr q)) (by positivity))]
  have d := mul_nonneg l (sub_nonneg.mpr q)
  linarith [mul_le_mul_of_nonneg_left m (mul_nonneg d (show 0 ≤ 1+c by positivity)),
    mul_le_mul_of_nonneg_left q d]

theorem radial (a : Range e s) (b : Range e t) (p : 0 ≤ c) (q : c ≤ 1) :
    |regular e (c*s) (c*t) 1-regular e s t 1| ≤ (1-c)/2 := by
  let r := fun v => regular e (c*s) (c*t) v-regular e s t v
  have y := a.lo
  have j : e < 1 := by linarith [a.hi]
  have aux (n : ℕ) (v : ℝ) (l : 0 ≤ v) (u : v ≤ 1) :
      |r v| ≤ v*((1-c)/2+e^n) := by
    induction n generalizing v with
    | zero =>
      have m := (abs_sub _ _).trans (add_le_add (remainder (a.shrink p q) (b.shrink p q) l u)
        (remainder a b l u))
      unfold r
      rw [pow_zero]
      linarith [mul_nonneg l (sub_nonneg.mpr q)]
    | succ n ih =>
      have h := ih (v*e) (mul_nonneg l y) ((mul_le_of_le_one_left y u).trans j.le)
      have f := step a b p q l u
      rw [← functional (a.shrink p q) (b.shrink p q) l u,← functional a b l u,
        show ∀ x y z w : ℝ, x+y-(z+w)=(x-z)+(y-w) by intros; ring] at f
      change |r v + r (v*e)| ≤ _ at f
      have d := abs_sub (r v+r (v*e)) (r (v*e))
      rw [add_sub_cancel_right] at d
      rw [pow_succ]
      linarith [mul_nonneg l (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left a.hi (mul_nonneg l (sub_nonneg.mpr q))]
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one y j
  have m := ge_of_tendsto (tendsto_const_nhds.add lim)
    (Eventually.of_forall fun n => by simpa only [one_mul] using aux n 1 zero_le_one le_rfl :
      ∀ᶠ n in atTop, |r 1| ≤ (1-c)/2+e^n)
  simpa using m

#print axioms step
#print axioms radial
end
end Passive.Ellipse
