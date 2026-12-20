import Passive.RimPairing
import Passive.RimApproach

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Set Nodes
variable (E : Band) (v : Param)

def coupling : Form := fun x y => cross (E.t x) y
def rimField (y : Phase) := (∫ x, E.total v (cos y.val) x ∂angles)/2

theorem coupling_cont : Continuous (Function.uncurry E.coupling) := by
  have c := E.ct
  have d : Continuous (fun p : Phase × Phase => distSq (E.t p.1) (cos p.2.val)) := by
    unfold distSq; fun_prop
  have h := d.log fun p => (dist_pos (E.t_lo p.1) (E.t_hi p.1) (cos_le_one p.2.val)).ne'
  change Continuous (fun p : Phase × Phase => cross (E.t p.1) p.2)
  simp_rw [cross_eq]
  exact h.div_const _

theorem finite_coupling : finite E.coupling :=
  E.coupling_cont.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem finite_reverse : finite (fun y x => E.coupling x y) :=
  (E.coupling_cont.comp continuous_swap).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem line_field (x : Phase) :
    pairWith (lineForm E) (E.line v).val x = pairWith E.coupling (E.q v) x + E.offset v := by
  refine Eq.trans ?_ (E.line_potential v x.val)
  rw [logPot,μ,integral_map E.ct.measurable.aemeasurable
    (by unfold axis; fun_prop : Measurable (fun z => log ‖axis (Arc.point E.a E.b x.val)-axis z‖)).aestronglyMeasurable,
    Profile.integral]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [lineForm,t]
  rw [axis,axis,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem circle_field (y : Phase) :
    E.rimField v y = pairWith (fun y x => E.coupling x y) (E.line v).val y -
      pairWith circleForm (E.q v) y/2 := by
  have c := E.ct
  have d : Continuous (fun x => distSq (E.t x) (cos y.val)) := by unfold distSq; fun_prop
  have h := d.log fun x => (dist_pos (E.t_lo x) (E.t_hi x) (cos_le_one y.val)).ne'
  simp only [rimField,total,pairWith,coupling,cross_eq,circleForm,line]
  rw [integral_sub (int _ (by fun_prop)) (E.swap v (neg_one_le_cos y.val)).1,
    (E.swap v (neg_one_le_cos y.val)).2,sub_div]
  simp_rw [← mul_div_assoc,integral_div]

theorem field_order (l : -1 < v.val) (y : Phase) :
    E.rimField v y ≤ E.level v ∧ (cos y.val ≤ v.val → E.rimField v y = E.level v) := by
  have a := neg_one_le_cos y.val
  have b := cos_le_one y.val
  have g := E.total_order l a b
  constructor
  · exact div_le_div_of_nonneg_right
      (integral_mono (E.total_int v a b) (E.total_int v le_rfl (by norm_num))
        (fun x => (g x).1)) (by norm_num)
  · intro h
    rw [rimField,level,funext (fun x => (g x).2 h)]

theorem field_end (y : Phase) : E.rimField rightEnd y = 0 :=
  ((E.field_order rightEnd (by norm_num [rightEnd]) y).2 (cos_le_one y.val)).trans E.level_end

#print axioms line_field
#print axioms circle_field
#print axioms field_end
end
end Passive.Sweep.Band
