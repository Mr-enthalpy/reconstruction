import Passive.SweepFeedback

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory
variable (E : Band) {u v : Param}

theorem frozen (h : u ≤ v) :
    (v.val-u.val)*(E.a+E.b)/12 ≤ E.changeR u v ∧
    E.changeR u v ≤ 5/2*(v.val-u.val)*(E.a+E.b) := by
  let d := v.val-u.val
  have hd : 0 ≤ d := sub_nonneg.mpr h
  let f := fun x => (E.R (v,x)-E.R (u,x))*E.p (u,x)
  have c := E.cR
  have i : Integrable f angles := int _ (by unfold f; fun_prop)
  have e (x) : d/6*E.t x ≤ f x ∧ f x ≤ (5*d)*E.t x := by
    have r : d*E.t x/2 ≤ E.R (v,x)-E.R (u,x) ∧ E.R (v,x)-E.R (u,x) ≤ 3*d*E.t x :=
      slope (E.t_lo x) (E.t_hi x) h
    have p := E.t_lo x
    have j := E.bounded (u,x)
    unfold f
    constructor
    · rw [show d/6*E.t x = d*E.t x/2*(1/3) by ring]
      exact mul_le_mul r.1 j.1 (by norm_num) ((by positivity : 0 ≤ d*E.t x/2).trans r.1)
    · rw [show 5*d*E.t x = 3*d*E.t x*(5/3) by ring]
      exact mul_le_mul r.2 j.2 (E.pos _) (by positivity)
  have l := integral_mono ((int _ E.ct).const_mul (d/6)) i (fun x => (e x).1)
  have r := integral_mono i ((int _ E.ct).const_mul (5*d)) (fun x => (e x).2)
  rw [integral_const_mul,E.mean] at l r
  change d*(E.a+E.b)/12 ≤ (∫ x, f x ∂angles) ∧ (∫ x, f x ∂angles) ≤ 5/2*d*(E.a+E.b)
  constructor <;> linarith

theorem stability (h : u ≤ v) :
    5/108 * (E.a+E.b) * (v.val-u.val) ≤ E.ratio v - E.ratio u ∧
    E.ratio v - E.ratio u ≤ 65/18 * (E.a+E.b) * (v.val-u.val) := by
  obtain ⟨a,b⟩ := abs_le.mp (E.feedback h)
  obtain ⟨l,r⟩ := E.frozen h
  constructor <;> linarith

theorem increasing : StrictMono E.ratio := by
  intro u v h
  have p : 0 < E.a+E.b := by linarith [E.lo,E.ab]
  have q : 0 < v.val-u.val := sub_pos.mpr h
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (E.stability h.le).1)

theorem selectArc {ρ : ℝ} (h : 1 ≤ ρ) :
    ∃! u, E.ratio u = min ρ (E.ratio rightEnd) := by
  obtain ⟨u,a,b⟩ := E.pick h
  have e : E.ratio u = min ρ (E.ratio rightEnd) := by
    have r : E.ratio u ≤ E.ratio rightEnd := E.increasing.monotone u.property.2
    rcases b with b|rfl
    · rw [← b,min_eq_left r]
    exact (min_eq_right a).symm
  exact ⟨u,e,fun _ j => E.increasing.injective (j.trans e.symm)⟩

#print axioms stability
#print axioms increasing
#print axioms selectArc
end
end Passive.Sweep.Band
