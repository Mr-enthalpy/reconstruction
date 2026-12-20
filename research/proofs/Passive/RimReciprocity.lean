import Passive.RimFields

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Set
variable (E : Band) (v u : Param)

theorem line_test :
    (∫ x, (E.line u).val x * pairWith (lineForm E) (E.line v).val x ∂angles) =
    (∫ x, (E.line u).val x * pairWith E.coupling (E.q v) x ∂angles) + E.offset v := by
  have c := (E.line u).cont
  simp_rw [E.line_field v,mul_add]
  rw [integral_add (paired_int E.finite_coupling c (E.q_cont v))
    ((int _ c).mul_const _),integral_mul_const,(E.line u).mass,one_mul]

theorem field_test {f : Phase → ℝ} (c : Continuous f) :
    Integrable (fun y => f y * E.rimField v y) angles ∧
    (∫ y, f y * E.rimField v y ∂angles) =
    (∫ x, (E.line v).val x * pairWith E.coupling f x ∂angles) -
      (∫ y, f y * pairWith circleForm (E.q v) y ∂angles)/2 := by
  have a := paired_int E.finite_reverse c (E.line v).cont
  have b := (paired_int finite_circle c (E.q_cont v)).div_const 2
  simp_rw [E.circle_field v,mul_sub,← mul_div_assoc]
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b,integral_div,swap_pair E.finite_coupling (E.line v).cont c]

theorem field_mean : (∫ y, E.rimField v y ∂angles) = 0 := by
  have b := (E.field_test v (continuous_const (y := (1:ℝ)))).2
  rw [symm_pair finite_circle (fun x y => by
    unfold circleForm pairLog testLog; rw [abs_sub_comm]) continuous_const (E.q_cont v)] at b
  have c (x) : pairWith E.coupling (fun _ => 1) x = 0 := by
    simpa [pairWith,coupling] using cross_zero (E.t_lo x) (E.t_hi x)
  have d (x) : pairWith circleForm (fun _ => 1) x = 0 := by
    simpa [pairWith,circleForm] using pair_zero (neg_one_le_cos x.val) (cos_le_one x.val)
  simpa [c,d] using b

theorem field_int : Integrable (E.rimField v) angles := by
  simpa using (E.field_test v (continuous_const (y := (1:ℝ)))).1

theorem reciprocal :
    E.offset v - E.offset u = (∫ y, E.q u y * E.rimField v y ∂angles) -
      (∫ y, E.q v y * E.rimField u y ∂angles) := by
  have b := symm_pair (finite_line E) (fun x y => by unfold lineForm; rw [abs_sub_comm])
    (E.line u).cont (E.line v).cont
  rw [E.line_test,E.line_test] at b
  rw [(E.field_test v (E.q_cont u)).2,(E.field_test u (E.q_cont v)).2,
    symm_pair finite_circle (fun x y => by unfold circleForm pairLog testLog; rw [abs_sub_comm])
      (E.q_cont u) (E.q_cont v)]
  linarith

def deficit (v : Param) (y : Phase) := E.level v - E.rimField v y
def exponent (v : Param) := E.level v - E.offset v

theorem deficit_int : Integrable (E.deficit v) angles :=
  (integrable_const _).sub (E.field_int v)

theorem deficit_mean : (∫ y, E.deficit v y ∂angles) = E.level v := by
  unfold deficit
  rw [integral_sub (integrable_const _) (E.field_int v),E.field_mean]
  simp

theorem exponent_gap :
    E.exponent v - E.exponent rightEnd = ∫ y, E.q rightEnd y * E.deficit v y ∂angles := by
  have g := E.reciprocal v rightEnd
  simp only [E.field_end,mul_zero,integral_zero,sub_zero] at g
  simp_rw [deficit,mul_sub]
  rw [integral_sub ((int _ (E.q_cont _)).mul_const _) (E.field_test _ (E.q_cont _)).1,
    integral_mul_const,E.q_mass,exponent,exponent,E.level_end]
  linarith

#print axioms reciprocal
#print axioms exponent_gap
#print axioms deficit_mean
end
end Passive.Sweep.Band
