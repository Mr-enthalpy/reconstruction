import Passive.CayleyPeak
import Passive.OvalPlateau

namespace Passive.Ellipse.Segment
noncomputable section
open MeasureTheory Charge Rim
variable (I : Segment 0)

def rim : Rim := ⟨I.a,I.b,I.low.left,I.ab,by linarith [I.high.right]⟩

theorem small_radius : I.rim.R ≤ 1/3 :=
  (radius_range I.low.left I.ab.le I.rim.hi).2.trans (by linarith [I.high.right])

theorem disk_cost : I.oval = I.rim.K := by
  funext n
  ext z
  have h := I.close n z
  change |cut n (regular 0 z.1.val z.2.val 1) z.1.val z.2.val -
    cut n (disk (move 0 z.1.val) (move 0 z.2.val)) (move 0 z.1.val) (move 0 z.2.val)| ≤ 3649*0^3 at h
  simp [move,sub_eq_zero] at h
  exact h

theorem disk_power (x : ℝ) (j : ℕ) : P 0 x (j+1) = x^(j+1) := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P,ih,pow_succ x (j+1)]; ring

variable (μ : Measure I.X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem M_pos (j : ℕ) : 0 ≤ I.M μ (j+1) :=
  integral_nonneg fun x => by rw [disk_power]; exact pow_nonneg (I.range x.property).left _

theorem peak_sum : HasSum (fun j => 2*I.M μ (j+1)) (I.rim.peak μ-1) := by
  let F (j : ℕ) (x : I.X) := 2*x.val^(j+1)
  have c (j) : Continuous (F j) := by unfold F; fun_prop
  have g := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h (j) (x : I.X) : ‖F j x‖ ≤ 2*(1/2:ℝ)^j := by
    have p := (I.range x.property).left
    have q : x.val ≤ 1/2 := by linarith [(I.range x.property).right]
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ p q (j+1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have d (x : I.X) : HasSum (fun j => F j x) (cayley x.val-1) := by
    have u : x.val < 1 := by linarith [(I.range x.property).right]
    convert ((hasSum_geometric_of_lt_one (I.range x.property).left u).mul_right x.val).mul_left 2 using 1
    · have a := sub_pos.mpr u; rw [cayley]; field_simp; ring
  have s := sum_avg (μ := μ) c (g.summable.mul_left 2) h d
  have cc : Continuous (fun x : I.X => cayley x.val) := I.rim.C_cont
  rw [integral_sub (integ cc) (integrable_const _)] at s
  simpa only [M,disk_power,F,integral_const_mul,integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul,Rim.peak] using s

#print axioms disk_cost
#print axioms peak_sum
end
end Passive.Ellipse.Segment
