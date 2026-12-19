import Passive.OvalPull

namespace Passive.Ellipse
noncomputable section
open Real MeasureTheory Set Arc Charge
variable {e s t r : ℝ}

theorem trial_bound (n : ℕ) (g : r ≤ 1) (s t : ℝ) :
    cut n r s t ≤ cap n (-(s:ℂ)) (-(t:ℂ)) + 1 := by
  have m : cap n (-(s:ℂ)) (-(t:ℂ)) = cut n 0 s t := by
    rw [cap,cut,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simp
  rw [m]
  by_cases h : s = t
  · subst t; simp [cut_same]
  rw [cut_off h,cut_off h,add_comm (min _ _) 1,add_min]
  exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))

namespace Segment
variable (S : Segment e)

theorem trial : ∃ B, Ellipse.feasible S.oval B := by
  have h : S.b ≤ 1/2 := by linarith [S.high.right]
  obtain ⟨p,U,_,_,_,g⟩ := oval_masses (η := 0) (t := 1) S.low.left S.ab h
    le_rfl zero_lt_one zero_le_one le_rfl
  let K : Costs Charge.Angle := fun n =>
    ⟨kernel (arcX S.a S.b) (arcX S.a S.b) n,
      (kernel (arcX S.a S.b) (arcX S.a S.b) n).continuous⟩
  have ok : Ellipse.feasible K U := by
    refine ⟨(p.1 : Measure Charge.Angle),inferInstance,fun n => ?_⟩
    have l := (g n).1
    rw [part,ProbabilityMeasure.toMeasure_prod] at l
    exact l
  let f : Charge.Angle → S.X := fun z => ⟨point S.a S.b z.val, inside S.ab z.val⟩
  have cf : Continuous f := by unfold f point; fun_prop
  refine ⟨U+1,Ellipse.push cf ?_ ok⟩
  intro n z
  have l := remainder (S.range (f z.1).property) (S.range (f z.2).property) zero_le_one le_rfl
  exact trial_bound n ((le_abs_self _).trans (l.trans (by norm_num))) _ _

theorem energy : |infimum S.oval - infimum S.round| ≤ 3649*e^3 := by
  obtain ⟨B,b⟩ := S.trial
  have h (n : ℕ) (z : S.X × S.X) :
      S.round n (Prod.map S.homeo S.homeo z) ≤ S.oval n z + 3649*e^3 := by
    linarith [(abs_le.mp (S.close n z)).1]
  have j (n : ℕ) (z : S.Y × S.Y) :
      S.oval n (Prod.map S.homeo.symm S.homeo.symm z) ≤ S.round n z + 3649*e^3 := by
    have l := (abs_le.mp (S.close n (Prod.map S.homeo.symm S.homeo.symm z))).2
    rw [show Prod.map S.homeo S.homeo (Prod.map S.homeo.symm S.homeo.symm z) = z by
      ext <;> simp] at l
    linarith
  have f := compare_inf S.homeo.continuous h b
  have v := compare_inf S.homeo.symm.continuous j (Ellipse.push S.homeo.continuous h b)
  rw [abs_le]
  constructor <;> linarith

#print axioms trial
#print axioms energy
end Segment
end
end Passive.Ellipse
