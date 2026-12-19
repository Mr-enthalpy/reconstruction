import Passive.OvalProbability
import Passive.OvalCross

namespace Passive.Ellipse
noncomputable section
open Charge MeasureTheory
variable {e s t : ℝ}

def cosMean (ν : Measure Angle) (j : ℕ) := ∫ x, co j x ∂ν
def sinMean (ν : Measure Angle) (j : ℕ) := ∫ x, si j x ∂ν

theorem cross_mean (a : Range e s) (ν : Measure Angle) [IsProbabilityMeasure ν] :
    HasSum (fun j : ℕ => P e s j*cosMean ν j / j) (∫ x, cross e s x ∂ν) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero]
  have h := sum_avg (μ := ν)
    (F := fun j x => P e s (j+1)*co (j+1) x/(j+1:ℕ))
    (fun j => by fun_prop)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 65/256) (by norm_num)).mul_left 2)
    (fun j x => cross_bound a x j) (cross_tail a)
  simpa only [integral_div,integral_const_mul,cosMean] using h

theorem formula27 (a : Range e s) (b : Range e t) :
    regular e s t 1 = -(∫ x, cross e s x ∂(source b).law) := by
  apply (total a b zero_le_one le_rfl).unique
  convert (cross_mean a (source b).law).neg using 1
  funext j
  cases j with
  | zero => simp [term,monomial]
  | succ j =>
    rw [term,monomial,cosMean,((source b).moments j).1]
    simp only [source,one_pow,one_mul]
    ring

namespace Segment
variable (I : Segment e) (μ : Measure I.X) [IsProbabilityMeasure μ]

def M (j : ℕ) := ∫ x, P e x.val j ∂μ
def correction := ∫ z, I.reg z ∂μ.prod μ
def coupling (ν : Measure Angle) := ∫ z, cross e z.1.val z.2 ∂μ.prod ν

theorem regular_mean :
    HasSum (fun j : ℕ => -(I.M μ j*I.M μ j)/j/(1+e^j)) (I.correction μ) := by
  have l (j : ℕ) : Continuous (fun z : I.X × I.X => term e z.1.val z.2.val 1 j) := by
    have c := continuous_P e j
    unfold term monomial
    fun_prop
  have h := sum_avg (μ := μ.prod μ) l
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/15) (by norm_num)).mul_left (4*1))
    (fun j z => term_bound (I.range z.1.property) (I.range z.2.property) zero_le_one le_rfl j)
    (f := I.reg) (fun z => total (I.range z.1.property) (I.range z.2.property) zero_le_one le_rfl)
  convert h using 1
  funext j
  simp only [term,monomial,one_pow,one_mul,integral_div,integral_neg,M]
  rw [integral_prod_mul (fun x : I.X => P e x.val j) (fun x : I.X => P e x.val j)]

theorem coupled_mean (ν : Measure Angle) [IsProbabilityMeasure ν] :
    HasSum (fun j : ℕ => I.M μ j * cosMean ν j / j) (I.coupling μ ν) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero]
  let F (j : ℕ) (z : I.X × Angle) := P e z.1.val (j+1)*co (j+1) z.2/(j+1:ℕ)
  have l (j : ℕ) : Continuous (F j) := by
    have c := continuous_P e (j+1)
    unfold F
    fun_prop
  have h := sum_avg (μ := μ.prod ν) l
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 65/256) (by norm_num)).mul_left 2)
    (fun j z => cross_bound (I.range z.1.property) z.2 j)
    (f := fun z => cross e z.1.val z.2) (fun z => cross_tail (I.range z.1.property) z.2)
  convert h using 1
  funext j
  unfold F cosMean M
  rw [integral_div,integral_prod_mul (fun x : I.X => P e x.val (j+1)) (co (j+1))]

end Segment
#print axioms formula27
#print axioms Segment.regular_mean
#print axioms Segment.coupled_mean
end
end Passive.Ellipse
