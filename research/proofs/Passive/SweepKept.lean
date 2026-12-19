import Passive.SweepFreeLog

namespace Passive.Sweep
noncomputable section
open Real MeasureTheory
variable {x u t : ℝ}

theorem kept_log (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (hu : u ≤ 1)
    (lx : -1 ≤ x) (hx : x ≤ 1) :
    (∫ y, kept u t (cos y.val) * pairLog x y ∂angles) =
    -((weight u t - 1)*log 2 + projectedLog u t x) := by
  have c := free_cont ht hi u
  have a := pair_int lx
  have b := (circle_test lx).2
  unfold kept
  simp_rw [sub_mul]
  rw [integral_sub (a.const_mul _) (product_int c a),integral_const_mul,pair_zero lx hx,
    mul_zero,zero_sub]
  simp_rw [pairLog,mul_add]
  rw [integral_add ((int _ c).mul_const _) (product_int c b),integral_mul_const,
    free_mass ht hi l.le hu,free_log ht hi l hu lx]
  ring

namespace Band
variable (E : Band) (v : Param)

def term (x : ℝ) (w : Phase) :=
  E.p (v,w)*(∫ y, E.retained ((v,w),y)*pairLog x y ∂angles)

theorem swap (lx : -1 ≤ x) :
    Integrable (E.term v x) angles ∧
    (∫ y, E.q v y * pairLog x y ∂angles) = ∫ w, E.term v x w ∂angles := by
  let f := fun w y => E.retained ((v,w),y) * E.p (v,w) * pairLog x y
  have c := E.retained_cont
  have cf : Continuous (fun p : Phase × Phase => E.retained ((v,p.1),p.2) * E.p (v,p.1)) := by
    fun_prop
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    ((pair_int lx).comp_snd angles).bdd_mul cf.aestronglyMeasurable
      ⟨C,fun p => h p (Set.mem_univ _)⟩
  have e (w) : (∫ y, f w y ∂angles) = E.term v x w := by
    simp only [f,term,mul_comm (E.retained _) (E.p _),mul_assoc,integral_const_mul]
  constructor
  · exact i.integral_prod_left.congr (Filter.Eventually.of_forall e)
  · refine Eq.trans ?_ ((integral_integral_swap i).symm.trans ?_)
    · simp only [f,q,integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall e)

#print axioms swap
end Band
#print axioms kept_log
end
end Passive.Sweep
