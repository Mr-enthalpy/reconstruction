import Passive.Toeplitz.ToeplitzSector
import Passive.RayEuclidean

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc Ray
open scoped ComplexConjugate
variable {d n N : ℕ}

def poly (x : Ray.Space d) := ∑ i, C (x i) * X^i.val

def signal (x : Ray.Space d) (z : ℂ) := ∑ i, x i*z^i.val

theorem eval_poly (x : Ray.Space d) (z : ℂ) : (poly x).eval z = signal x z := by
  simp [poly,signal,eval_finset_sum]

theorem poly_degree (x : Ray.Space d) (p : 0 < N) (h : ∀ i : Fin d, N ≤ i.val → x i = 0) :
    (poly x).natDegree < N := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt p (show 0 < 1 by decide))
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases b : N ≤ i.val
  · simp [h _ b]
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow];omega)

theorem energy (x : Ray.Space d) :
    (∫ θ, ‖signal x (unitCircle θ)‖^2 ∂law) = ‖x‖^2 := by
  by_cases p : 0 < d
  · have h := poly_degree x p (by intro i l;omega)
    simp_rw [← eval_poly,Nodes.parseval h,EuclideanSpace.norm_sq_eq]
    simp [poly,Fin.val_inj]
  · have z := Nat.eq_zero_of_not_pos p
    subst d
    simp [signal,EuclideanSpace.norm_sq_eq]

def Regular (a : ℂ → ℂ) := Continuous (fun θ => a (unitCircle θ))

theorem signal_cont (x : Ray.Space d) : Regular (signal x) := by
  unfold Regular signal unitCircle
  fun_prop

def coeff (a : ℂ → ℂ) (x : Ray.Space d) (i : ℕ) :=
  ∫ θ, a (unitCircle θ)*signal x (unitCircle θ)*conj (unitCircle θ ^ i) ∂law

theorem coeff_int {a : ℂ → ℂ} (p : Regular a) (x : Ray.Space d) (i : ℕ) :
    Integrable (fun θ => a (unitCircle θ)*signal x (unitCircle θ)*conj (unitCircle θ ^ i)) law := by
  apply law_integrable
  exact (Continuous.mul p (signal_cont x)).mul (by unfold unitCircle;fun_prop)

def op {a : ℂ → ℂ} (p : Regular a) (d n : ℕ) : Ray.Space d →ₗ[ℂ] Ray.Space n where
  toFun x := WithLp.toLp 2 fun i => coeff a x i.val
  map_add' x y := by
    ext1 i
    change coeff a (x+y) i.val = coeff a x i.val + coeff a y i.val
    have e (z : ℂ) : signal (x+y) z = signal x z + signal y z := by
      simp [signal,add_mul,sum_add_distrib]
    simp only [coeff,e,mul_add,add_mul]
    exact integral_add (coeff_int p x i.val) (coeff_int p y i.val)
  map_smul' b x := by
    ext1 i
    change coeff a (b • x) i.val = b * coeff a x i.val
    have e (z : ℂ) : signal (b • x) z = b * signal x z := by
      simp [signal,mul_sum,mul_assoc]
    unfold coeff
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by dsimp only;rw [e];ring

theorem pairing {a : ℂ → ℂ} (p : Regular a) (x : Ray.Space d) (y : Ray.Space n) :
    inner ℂ y (op p d n x) =
      ∫ θ, a (unitCircle θ)*signal x (unitCircle θ)*conj (signal y (unitCircle θ)) ∂law := by
  let g (i : Fin n) (θ : ℝ) := a (unitCircle θ)*signal x (unitCircle θ)*
      conj (unitCircle θ ^ i.val)*conj (y i)
  have h (i) : Integrable (g i) law := (coeff_int p x i.val).mul_const _
  have e (z : ℂ) : a z*signal x z*conj (signal y z) =
      ∑ i, a z*signal x z*conj (z ^ i.val)*conj (y i) := by
    rw [show signal y z = ∑ i, y i*z^i.val from rfl,map_sum,mul_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul];ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => h i),PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,integral_mul_const]
  rfl

#print axioms energy
#print axioms pairing
end
end Passive.Toeplitz
