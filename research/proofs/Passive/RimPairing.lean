import Passive.SweepClosed

/-! Reciprocity for the logarithms on the line and on the circle. -/
namespace Passive.Sweep
noncomputable section
open Real MeasureTheory Filter Set Arc

abbrev Form := Phase → Phase → ℝ
def finite (K : Form) := Integrable (Function.uncurry K) (angles.prod angles)

theorem finite_of_mean (K : Form) (b m : ℝ)
    (j : Measurable (Function.uncurry K))
    (a : ∀ x y, K x y ≤ b) (i : ∀ x, Integrable (K x) angles)
    (e : ∀ x, (∫ y, K x y ∂angles) = m) : finite K := by
  let g := fun p => b-Function.uncurry K p
  have d : Integrable g (angles.prod angles) := by
    refine (integrable_prod_iff (show Measurable g from measurable_const.sub j).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => (integrable_const b).sub (i x),?_⟩
    have p (x y) : ‖g (x,y)‖ = b-K x y := by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g (x,y) from sub_nonneg.mpr (a x y))]
      rfl
    simp_rw [p,integral_sub (integrable_const b) (i _),e]
    exact integrable_const _
  simpa only [g,Pi.sub_def,sub_sub_cancel,finite] using (integrable_const b).sub d

def circleForm : Form := fun x y => pairLog (cos x.val) y

theorem finite_circle : finite circleForm := by
  apply finite_of_mean _ (log 2+2) 0
  · unfold Function.uncurry circleForm pairLog testLog
    fun_prop
  · intro x y
    refine add_le_add le_rfl ((log_le_self (abs_nonneg _)).trans ?_)
    exact abs_le.mpr ⟨by linarith [neg_one_le_cos x.val,cos_le_one y.val],
      by linarith [neg_one_le_cos y.val,cos_le_one x.val]⟩
  · exact fun x => pair_int (neg_one_le_cos x.val)
  · exact fun x => pair_zero (neg_one_le_cos x.val) (cos_le_one x.val)

def lineForm (E : Band) : Form := fun x y => log |E.t x-E.t y|

theorem finite_line (E : Band) : finite (lineForm E) := by
  apply finite_of_mean _ 1 (log ((E.b-E.a)/4))
  · have c := E.ct
    unfold Function.uncurry lineForm
    fun_prop
  · intro x y
    apply (log_le_self (abs_nonneg _)).trans
    exact abs_le.mpr ⟨by linarith [E.t_lo x,E.t_hi y],by linarith [E.t_lo y,E.t_hi x]⟩
  · exact fun x => line_int E.ab x.val
  · intro x
    simpa [series,den,lineForm,lineLog,Band.t] using
      line_integral E.ab (by norm_num : ‖(0:ℂ)‖ < 1) x.val

def pairWith (K : Form) (g : Phase → ℝ) (x : Phase) := ∫ y, g y*K x y ∂angles

theorem weighted_finite {K : Form} {f g : Phase → ℝ} (a : finite K)
    (cf : Continuous f) (cg : Continuous g) :
    Integrable (Function.uncurry fun x y => f x*(g y*K x y)) (angles.prod angles) := by
  have c : Continuous (fun p : Phase × Phase => f p.1*g p.2) := by fun_prop
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  unfold finite at a
  simpa only [Function.uncurry,mul_assoc] using a.bdd_mul c.aestronglyMeasurable
    ⟨C,fun p => h p (mem_univ _)⟩

theorem paired_int {K : Form} {f g : Phase → ℝ} (a : finite K)
    (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun x => f x * pairWith K g x) angles := by
  simpa only [Function.uncurry,integral_const_mul,pairWith] using
    (weighted_finite a cf cg).integral_prod_left

theorem swap_pair {K : Form} {f g : Phase → ℝ} (a : finite K)
    (cf : Continuous f) (cg : Continuous g) :
    (∫ x, f x * pairWith K g x ∂angles) = ∫ y, g y * pairWith (fun y x => K x y) f y ∂angles := by
  have m := integral_integral_swap (weighted_finite a cf cg)
  simp_rw [pairWith,← integral_const_mul]
  exact m.trans (by simp_rw [mul_left_comm (f _) (g _) (K _ _)])

theorem symm_pair {K : Form} {f g : Phase → ℝ} (a : finite K)
    (e : ∀ x y, K x y = K y x) (cf : Continuous f) (cg : Continuous g) :
    (∫ x, f x * pairWith K g x ∂angles) = ∫ y, g y * pairWith K f y ∂angles := by
  rw [swap_pair a cf cg,show (fun y x => K x y) = K from funext fun y => funext fun x => e x y]

#print axioms finite_circle
#print axioms finite_line
#print axioms symm_pair
end
end Passive.Sweep
