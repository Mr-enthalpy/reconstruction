import Passive.SweepKept
import Passive.SweepPairLaw

namespace Passive.Sweep.Band
noncomputable section
open Real MeasureTheory Nodes
variable {E : Band} {k m : ℕ} {z : ℂ} {v : Param} {x : ℝ}

def total (E : Band) (v : Param) (x : ℝ) (w : Phase) :=
  E.p (v,w)*log (distSq (E.t w) x) - E.term v x w

theorem total_int (E : Band) (v : Param) (lx : -1 ≤ x) (hx : x ≤ 1) :
    Integrable (E.total v x) angles := by
  have c := E.ct
  have d : Continuous (fun w => distSq (E.t w) x) := by unfold distSq; fun_prop
  have h := d.log fun w => (dist_pos (E.t_lo w) (E.t_hi w) hx).ne'
  exact (int (fun w => E.p (v,w)*log (distSq (E.t w) x)) (by fun_prop)).sub (E.swap v lx).1

theorem Match.total_eq (s : E.Match k m) (hm : 0 < m) (hz : ‖z‖ = 1) :
    2*E.candidate s z = k * ∫ w, E.total s.arc (-z.re) w ∂angles := by
  obtain ⟨lx,hx⟩ := coordinate_range hz
  have c := E.ct
  have d : Continuous (fun w => distSq (E.t w) (-z.re)) := by unfold distSq; fun_prop
  have h := d.log fun w => (dist_pos (E.t_lo w) (E.t_hi w) hx).ne'
  rw [candidate,actual,mul_add,mul_left_comm (2:ℝ) (k:ℝ),mul_left_comm (2:ℝ) (m:ℝ),
    E.line_on_unit _ hz,s.complement_log hm hz,(E.swap s.arc lx).2]
  unfold total
  rw [integral_sub (int _ (by fun_prop)) (E.swap s.arc lx).1]
  ring

theorem total_formula (E : Band) (l : -1 < v.val) (lx : -1 ≤ x) (hx : x ≤ 1) (w : Phase) :
    E.total v x w = E.p (v,w)*(log (distSq (E.t w) x) + projectedLog v (E.t w) x +
      (weight v (E.t w) - 1)*log 2) := by
  unfold total term retained
  rw [kept_log (E.t_lo w) (E.t_hi w) l v.property.2 lx hx]
  ring

theorem total_order (E : Band) (l : -1 < v.val) (lx : -1 ≤ x) (hx : x ≤ 1) (w : Phase) :
    E.total v x w ≤ E.total v (-1) w ∧ (x ≤ v.val → E.total v x w = E.total v (-1) w) := by
  have b : (-1:ℝ) ≤ 1 := by norm_num
  have a := arc_field (E.t_lo w) (E.t_hi w) l v.property.2 lx hx
  have j := (arc_field (E.t_lo w) (E.t_hi w) l v.property.2 le_rfl b).2 l.le
  rw [E.total_formula l lx hx,E.total_formula l le_rfl b,j]
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add a.1 le_rfl) (E.pos _),
    fun h => by rw [a.2 h]⟩

theorem Match.arc_open (s : E.Match k m) (hk : 0 < k) (hm : 0 < m) : -1 < s.arc.val := by
  have a : 0 < (k:ℝ) := by exact_mod_cast hk
  have b : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : (1:ℝ) < (k+m:ℝ)/k := by rw [lt_div_iff₀ a]; linarith
  have j := E.increasing (show left < rightEnd from (by norm_num : (-1:ℝ) < 1))
  have r : E.ratio left < E.ratio s.arc := by
    rw [s.mass hk]
    exact lt_min (E.start.trans_lt e) j
  exact E.increasing.lt_iff_lt.mp r

#print axioms total_order
#print axioms Match.total_eq
#print axioms Match.arc_open
end
end Passive.Sweep.Band
