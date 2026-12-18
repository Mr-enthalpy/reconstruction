import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Exact equality of two scenes, without a positive lower envelope on all pixels. -/
namespace Passive.Split
noncomputable section
open Metric
open scoped NNReal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {d L M R : ℝ} {P : X → X} {x : X}
  {E D K : X →ₗ[ℝ] Y} {J : Y →ₗ[ℝ] X × ℝ}

structure Parts (P : X → X) : Prop where
  zero : P 0 = 0
  diff : ∀ x, P x - P (-x) = x
  lip : ∀ x y, ‖P x-P y‖ ≤ ‖x-y‖

omit [NormedSpace ℝ X] in
theorem Parts.small (p : Parts P) (x : X) : ‖P x‖ ≤ ‖x‖ := by
  simpa [p.zero] using p.lip x 0

def Cap {U V : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (f : U → V) (a : ℝ) := ∀ x, ‖f x‖ ≤ a * ‖x‖

def forcing (E D : X →ₗ[ℝ] Y) (P : X → X) (x : X) (v : X × ℝ) :=
  E (x+P (-v.1)) - v.2 • D (P v.1)

theorem change_bound (p : Parts P) (he : Cap E d) (hd : Cap D L)
    (d0 : 0 ≤ d) (l0 : 0 ≤ L) {v w : X × ℝ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖forcing E D P x v - forcing E D P x w‖ ≤ (d+2*R*L)*‖v-w‖ := by
  have diff : ‖v.1-w.1‖ ≤ ‖v-w‖ := norm_fst_le (v-w)
  have ds : ‖v.2-w.2‖ ≤ ‖v-w‖ := norm_snd_le (v-w)
  have rp := (norm_nonneg v).trans hv
  have neg : ‖P (-v.1)-P (-w.1)‖ ≤ ‖v-w‖ := by
    apply (p.lip _ _).trans
    rw [neg_sub_neg,norm_sub_rev]
    exact diff
  have e : ‖E (x+P (-v.1))-E (x+P (-w.1))‖ ≤ d*‖v-w‖ := by
    rw [← map_sub,add_sub_add_left_eq_sub]
    exact (he _).trans (mul_le_mul_of_nonneg_left neg d0)
  have f : ‖v.2 • (D (P v.1)-D (P w.1))‖ ≤ R*(L*‖v-w‖) := by
    rw [norm_smul,← map_sub]
    exact mul_le_mul ((norm_snd_le v).trans hv)
      ((hd _).trans (mul_le_mul_of_nonneg_left ((p.lip _ _).trans diff) l0))
      (norm_nonneg _) rp
  have g : ‖(v.2-w.2) • D (P w.1)‖ ≤ ‖v-w‖*(L*R) := by
    rw [norm_smul]
    exact mul_le_mul ds
      ((hd _).trans (mul_le_mul_of_nonneg_left ((p.small _).trans ((norm_fst_le w).trans hw)) l0))
      (norm_nonneg _) (norm_nonneg _)
  unfold forcing
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  rw [show v.2 • D (P v.1) - w.2 • D (P w.1) =
      v.2 • (D (P v.1)-D (P w.1)) + (v.2-w.2) • D (P w.1) by
        rw [smul_sub,sub_smul,sub_add_sub_cancel]]
  linarith [norm_add_le (v.2 • (D (P v.1)-D (P w.1))) ((v.2-w.2) • D (P w.1))]

theorem on_ball {Z : Type} [NormedAddCommGroup Z] [CompleteSpace Z] (F : Z → Z)
    (hr : 0 ≤ R) (h0 : ‖F 0‖ ≤ R/2)
    (lip : ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖F v-F w‖ ≤ 1/2 * ‖v-w‖) :
    ∃ v, ‖v‖ ≤ R ∧ F v = v := by
  let S := closedBall (0 : Z) R
  have mem (x : Z) : x ∈ S ↔ ‖x‖ ≤ R := by simp [S,mem_closedBall]
  have maps : Set.MapsTo F S S := by
    intro v hv
    have a := (mem v).mp hv
    have e := lip v 0 a (by simpa using hr)
    rw [sub_zero] at e
    exact (mem _).mpr (by linarith [norm_le_norm_sub_add (F v) (F 0)])
  have c : ContractingWith (1/2 : ℝ≥0) (maps.restrict F S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    have e := lip v w ((mem _).mp v.property) ((mem _).mp w.property)
    change dist (F v) (F w) ≤ ((1/2 : ℝ≥0) : ℝ)*dist (v : Z) (w : Z)
    simpa [dist_eq_norm] using e
  obtain ⟨v,hv,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps c ((mem 0).mpr (by simpa using hr)) (edist_ne_top _ _)
  exact ⟨v,(mem _).mp hv,e⟩

variable [CompleteSpace X]

/-- K is the second state at the base ratio, E is first minus second,
D is the second state's derivative. J solves the augmented linear problem. -/
theorem collide (p : Parts P) (he : Cap E d) (hd : Cap D L) (hj : Cap J M)
    (d0 : 0 ≤ d) (l0 : 0 ≤ L) (m0 : 0 ≤ M) (hr : 0 ≤ R)
    (small : M*(d+2*R*L) ≤ 1/2) (base : M*(d*‖x‖) ≤ R/2)
    (solve : ∀ y, K (J y).1 + (J y).2 • D x = y) :
    ∃ (w : X) (u : ℝ), ‖w‖ ≤ R ∧ |u| ≤ R ∧
      (K+E) (x+P (-w)) = (K+u • D) (x+P w) := by
  let F := fun v => J (forcing E D P x v)
  have start : ‖F 0‖ ≤ R/2 := by
    have h : F 0 = J (E x) := by simp [F,forcing,p.zero]
    rw [h]
    exact (hj _).trans ((mul_le_mul_of_nonneg_left (he _) m0).trans base)
  have lip (v w : X × ℝ) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
      ‖F v-F w‖ ≤ 1/2 * ‖v-w‖ := by
    unfold F
    rw [← map_sub]
    apply (hj _).trans
    apply (mul_le_mul_of_nonneg_left (change_bound p he hd d0 l0 hv hw) m0).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
  obtain ⟨v,hv,eq⟩ := on_ball F hr start lip
  refine ⟨v.1,v.2,(norm_fst_le v).trans hv,(norm_snd_le v).trans hv,?_⟩
  have a := solve (forcing E D P x v)
  unfold F at eq
  rw [eq,forcing] at a
  have g : K (P v.1) - K (P (-v.1)) = K v.1 := by rw [← map_sub,p.diff]
  rw [← g] at a
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add K,map_add K,map_add D,smul_add,eq_add_of_sub_eq a.symm]
  abel

omit [CompleteSpace X] in
theorem displacement (p : Parts P) (he : Cap E d) (hd : Cap D L)
    (l0 : 0 ≤ L) (d0 : 0 ≤ d) {w : X} {u : ℝ} (hw : ‖w‖ ≤ R)
    (normal : Y →ₗ[ℝ] ℝ) (hn : Cap normal 1) (hz : ∀ x, normal (K x) = 0)
    (eq : (K+E) (x+P (-w)) = (K+u • D) (x+P w)) :
    |normal (E x)| ≤ |u| *(L*(‖x‖+R)) + d*R := by
  have a := congrArg normal eq
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add normal,
    map_add normal,hz,hz,zero_add,zero_add,map_smul,smul_eq_mul,map_add E,map_add normal] at a
  have unit (z : Y) : |normal z| ≤ ‖z‖ := by simpa using hn z
  have neg : |normal (E (P (-w)))| ≤ d*R := by
    apply (unit _).trans
    apply (he _).trans
    apply mul_le_mul_of_nonneg_left _ d0
    simpa using (p.small (-w)).trans (by simpa using hw : ‖-w‖ ≤ R)
  have pos : |normal (D (x+P w))| ≤ L*(‖x‖+R) :=
    (unit _).trans ((hd _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl ((p.small w).trans hw))) l0))
  rw [show normal (E x) = u * normal (D (x+P w)) - normal (E (P (-w))) from
    eq_sub_of_add_eq a]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left pos (abs_nonneg _)) neg

#print axioms collide
#print axioms displacement
end
end Passive.Split
