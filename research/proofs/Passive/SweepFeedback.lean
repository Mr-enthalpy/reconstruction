import Passive.SweepVariation

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory
variable (E : Band) {u v : Param}

def changeR (u v : Param) := ∫ x, (E.R (v,x) - E.R (u,x))*E.p (u,x) ∂angles
def changeP (u v : Param) := ∫ x, |E.p (v,x)-E.p (u,x)| ∂angles

theorem comparison (h : u ≤ v) (y : Phase) :
    |E.p (v,y)-E.p (u,y)| ≤ 2/5 * E.changeP u v + 4/5 * E.changeR u v := by
  let w := fun x => entry E.K v x y
  let z := fun x => entry E.K u x y
  let f := fun x => E.p (v,x)
  let g := fun x => E.p (u,x)
  have cw : Continuous w := by unfold w entry; fun_prop
  have cz : Continuous z := by unfold z entry; fun_prop
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have eq : (∫ x, f x ∂angles) = ∫ x, g x ∂angles :=
    (E.stationary.1 _).trans (E.stationary.1 _).symm
  have p := centered (H := fun x => |f x-g x|) cf cg cw (by fun_prop) eq
    (fun x => E.bound v x y) (fun x => le_rfl)
  rw [E.stationary.2 v y,E.stationary.2 u y]
  refine (abs_sub_le _ (∫ x, w x*g x ∂angles) _).trans (add_le_add p ?_)
  have c := E.cR
  change |(∫ x, w x*g x ∂angles) - ∫ x, z x*g x ∂angles| ≤ _
  rw [← integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),changeR,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (int _ (by fun_prop)) (int _ (by fun_prop))
  intro x
  dsimp only
  have a : 0 ≤ g x := E.pos _
  rw [← sub_mul,abs_mul,abs_of_nonneg a,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (E.variation h x y) a

theorem response (h : u ≤ v) : E.changeP u v ≤ 4/3 * E.changeR u v := by
  have p := integral_mono (int (σ := angles) (fun x => |E.p (v,x)-E.p (u,x)|)
    (by fun_prop)) (integrable_const _) (E.comparison h)
  simp [measureReal_def] at p
  change E.changeP u v ≤ _ at p
  linarith

theorem feedback (h : u ≤ v) :
    |(E.ratio v - E.ratio u) - E.changeR u v| ≤ 4/9 * E.changeR u v := by
  have c := E.cR
  have p := centered (w := fun x => E.R (v,x))
    (f := fun x => E.p (v,x)) (g := fun x => E.p (u,x))
    (H := fun x => |E.p (v,x)-E.p (u,x)|)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    ((E.stationary.1 _).trans (E.stationary.1 _).symm)
    (C := 1/3) (c := 4/3) (fun x => by
      have w : 1 ≤ E.R (v,x) ∧ E.R (v,x) ≤ 5/3 :=
        range_weight (E.t_lo x) (E.t_hi x) v
      rw [abs_le]; constructor <;> linarith [w.1,w.2]) (fun _ => le_rfl)
  have g := E.response h
  unfold changeP at g
  have eq : E.ratio v - E.ratio u - E.changeR u v =
      (∫ x, E.R (v,x)*E.p (v,x) ∂angles) - ∫ x, E.R (v,x)*E.p (u,x) ∂angles := by
    unfold ratio changeR
    simp_rw [sub_mul]
    rw [integral_sub (int _ (by fun_prop)) (int _ (by fun_prop))]
    ring
  rw [eq]
  linarith

#print axioms response
#print axioms feedback
end
end Passive.Sweep.Band
