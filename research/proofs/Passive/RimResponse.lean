import Passive.RimVariation

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Filter Topology Set
variable (E : Band) (v : Param) {u : ℕ → Param}

theorem entry_bound (x y : Phase) :
    |entry E.K rightEnd x y-entry E.K v x y| ≤ 2*E.changeK v x := by
  have c := E.retained_cont
  have b := E.cβ
  let f (u : Param) := fun z => E.retained ((u,x),z)
  have cf (u) : Continuous (f u) := by unfold f; fun_prop
  have cw : Continuous (fun z => E.β (z,y)) := by fun_prop
  have eq : (∫ z, f rightEnd z ∂angles) = ∫ z, f v z ∂angles :=
    (E.retained_mass _).trans (E.retained_mass _).symm
  have a := centered (cf rightEnd) (cf v) cw
    (H := fun z => |f rightEnd z-f v z|) (by fun_prop) eq (c := 1) (C := 2)
    (fun z => ((density E.lo E.ab E.hi (unit_phase z.val)).1 y).trans (by norm_num))
    (fun _ => le_rfl)
  simp_rw [mul_comm (E.β _)] at a
  exact a

theorem small_change (y : Phase) :
    |E.p (rightEnd,y)-E.p (v,y)| ≤ 2/5*E.changeP v rightEnd +
      4*(∫ x, E.changeK v x ∂angles) := by
  let w := fun x => entry E.K rightEnd x y
  let z := fun x => entry E.K v x y
  let f := fun x => E.p (rightEnd,x)
  let g := fun x => E.p (v,x)
  have cw : Continuous w := by unfold w entry; fun_prop
  have cz : Continuous z := by unfold z entry; fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have eq : (∫ x, f x ∂angles) = ∫ x, g x ∂angles :=
    (E.stationary.1 _).trans (E.stationary.1 _).symm
  have p := centered (H := fun x => |f x-g x|) cf cg cw (by fun_prop) eq
    (fun x => E.bound rightEnd x y) (fun x => le_rfl)
  rw [E.stationary.2 rightEnd y,E.stationary.2 v y]
  refine (abs_sub_le _ (∫ x, w x*g x ∂angles) _).trans (add_le_add p ?_)
  change |(∫ x, w x*g x ∂angles) - ∫ x, z x*g x ∂angles| ≤ _
  rw [← integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (int _ (by fun_prop)) ((int _ (E.changeK_cont v)).const_mul _)
  intro x
  dsimp only
  have a : 0 ≤ g x := E.pos _
  have b : g x ≤ 2 := (E.bounded _).2.trans (by norm_num)
  rw [← sub_mul,abs_mul,abs_of_nonneg a]
  have j := E.entry_bound v x y
  exact (mul_le_mul j b a ((abs_nonneg _).trans j)).trans (le_of_eq (by ring))

theorem small_response :
    E.changeP v rightEnd ≤ 7*(∫ x, E.changeK v x ∂angles) := by
  have a := integral_mono (int (σ := angles) (fun x => |E.p (rightEnd,x)-E.p (v,x)|)
    (by fun_prop)) (integrable_const _) (E.small_change v)
  simp [measureReal_def] at a
  change E.changeP v rightEnd ≤ _ at a
  have b : 0 ≤ ∫ x, E.changeK v x ∂angles := integral_nonneg fun x => (E.changeK_bound v x).1
  linarith

theorem small_mass :
    |(E.ratio rightEnd - E.ratio v) - E.changeR v rightEnd| ≤
      14*(∫ x, E.changeK v x ∂angles) := by
  have c := E.cR
  have ck := E.changeK_cont v
  have i : Integrable (fun x => |E.p (rightEnd,x)-E.p (v,x)|) angles := int _ (by fun_prop)
  have e : E.ratio rightEnd - E.ratio v - E.changeR v rightEnd =
      ∫ x, E.R (rightEnd,x)*(E.p (rightEnd,x)-E.p (v,x)) ∂angles := by
    unfold ratio changeR
    simp_rw [sub_mul,mul_sub]
    rw [integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),
      integral_sub (int _ (by fun_prop)) (int _ (by fun_prop))]
    ring
  rw [e]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (show 2*E.changeP v rightEnd ≤ _ from by linarith [E.small_response v])
  rw [changeP,← integral_const_mul]
  apply integral_mono (int _ (by fun_prop)) (i.const_mul _)
  intro x
  dsimp only
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨l,h⟩ := range_weight (E.t_lo x) (E.t_hi x) rightEnd
  unfold R
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms small_mass
end
end Passive.Sweep.Band
