import Passive.Mixed
import Passive.ArcShift

namespace Passive.Arc
noncomputable section
open MeasureTheory Real Finset Sensor Principal Quantile
open scoped ComplexConjugate

def law : Measure ℝ :=
  ENNReal.ofReal π⁻¹ • volume.restrict (Set.Ioc (0:ℝ) π)

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ π⁻¹),pi_ne_zero]

theorem law_integrable {f : ℝ → ℂ} (h : Continuous f) : Integrable f law :=
  (h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top

theorem law_avg (f : ℝ → ℝ) : (∫ θ, f θ ∂law) = Cosine.avg f := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    Cosine.avg,intervalIntegral.integral_of_le pi_pos.le,div_eq_inv_mul]

def unitCircle (θ : ℝ) : ℂ := Complex.exp (2 * Complex.I * θ)

theorem cyc (m : ℤ) :
    (∫ θ, Complex.exp ((m * 2 * Complex.I) * θ) ∂law) =
      if m = 0 then 1 else 0 := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le pi_pos.le]
  by_cases h : m = 0
  · simp [h,intervalIntegral.integral_const,pi_ne_zero]
  have hm : (m : ℂ) * 2 * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h) (by norm_num)) Complex.I_ne_zero
  rw [if_neg h,integral_exp_mul_complex hm,
    show (m:ℂ) * 2 * Complex.I * π = (m:ℂ)*(2*π*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem circle_pair (j k : ℕ) :
    (∫ θ, unitCircle θ ^ j * conj (unitCircle θ ^ k) ∂law) =
      if j = k then 1 else 0 := by
  have eq (θ : ℝ) : unitCircle θ ^ j * conj (unitCircle θ ^ k) =
      Complex.exp ((((j:ℤ)-k:ℤ) : ℂ) * 2 * Complex.I * θ) := by
    unfold unitCircle
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,
      ← Complex.exp_add]
    congr 1
    simp only [map_mul,map_natCast,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
      Int.cast_sub,Int.cast_natCast]
    ring
  simp_rw [eq]
  rw [cyc]
  simp [sub_eq_zero]

variable {n : ℕ}

def mat (e : OrthonormalBasis (Fin n) ℝ (Space n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun j i => (e j i : ℂ))

theorem cont_feature (A : Matrix (Fin n) (Fin n) ℂ) {x : ℝ → ℂ} (h : Continuous x)
    (j k : Fin n) : Continuous (fun t => feature A j (x t) * conj (feature A k (x t))) := by
  unfold feature
  fun_prop

theorem circle_diag (e : OrthonormalBasis (Fin n) ℝ (Space n)) :
    Diagonal law (mat e) unitCircle (fun _ => 1) := by
  have hc : Continuous unitCircle := by unfold unitCircle; fun_prop
  refine ⟨fun j k => law_integrable (cont_feature _ hc j k),?_⟩
  intro j k
  let t (i l : Fin n) (θ : ℝ) :=
    ((e j i * e k l : ℝ) : ℂ) * (unitCircle θ ^ i.val * conj (unitCircle θ ^ l.val))
  have ht (i l : Fin n) : Integrable (t i l) law := law_integrable (by unfold t; fun_prop)
  have eq (θ : ℝ) :
      feature (mat e) j (unitCircle θ) * conj (feature (mat e) k (unitCircle θ)) =
      ∑ i, ∑ l, t i l θ := by
    simp only [feature,mat,Matrix.of_apply,map_sum,sum_mul,map_mul,Complex.conj_ofReal]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    unfold t
    rw [Complex.ofReal_mul]
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun l _ => ht i l))]
  have rowInt (i : Fin n) : (∫ θ, ∑ l, t i l θ ∂law) = ↑(e j i * e k i) := by
    rw [integral_finset_sum _ (fun l _ => ht i l)]
    simp only [t,integral_const_mul,circle_pair,Fin.val_inj]
    simp
  simp_rw [rowInt]
  have h := orthonormal_iff_ite.mp e.orthonormal j k
  rw [real_inner_comm] at h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    star_trivial] at h
  rw [← Complex.ofReal_sum]
  change ((∑ i, e j i * e k i : ℝ) : ℂ) = _
  change (∑ i, e j i * e k i) = _ at h
  rw [h]
  split <;> simp

#print axioms circle_diag
end
end Passive.Arc
