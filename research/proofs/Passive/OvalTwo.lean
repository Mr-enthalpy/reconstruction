import Passive.OvalJointLimit

namespace Passive.Ellipse.Two
noncomputable section
open Sensor Finset Real
variable {e f l t s r : ℝ} {x y : Space 2}

def A (e : ℝ) (x : Space 2) := x 0/(1+e)
def B (e : ℝ) (x : Space 2) := x 1/(1+e)

theorem projection (w : Space 3) (e l t : ℝ) (x : Space 2) :
    inner ℝ w ((camera 1 e l).op t x) =
      (flux e l t*A e x+e*B e x)*w 0+(A e x+flux e l t*B e x)*w 1+B e x*w 2 := by
  rw [equation23]
  simp [A,B,inner_add_right,real_inner_smul_right,leftPath,embed_dot,
    Fin.sum_univ_two,discard]
  ring

theorem pixels (eq : (camera 1 e l).op t x = (camera 1 f l).op s y) :
    (flux e l t-flux f l s)*(A e x-flux f l s*B e x) = (f-e)*B e x := by
  have a (i : Fin 3) := congrArg (inner ℝ (Sensor.source i)) eq
  simp only [projection] at a
  have j := a 0
  have k := a 1
  have m := a 2
  simp +decide [Sensor.source,EuclideanSpace.single_apply] at j k m
  rw [← m] at j k
  linarith [congrArg (fun z => flux f l s*z) k]

theorem monotone (he : 0 ≤ e) (h : e ≤ f) (v : Range f (flux f l s))
    (hx : Valid 0 x) (eq : (camera 1 e l).op t x = (camera 1 f l).op s y) :
    flux f l s ≤ flux e l t := by
  have a : 0 < A e x-flux f l s*B e x := by
    rw [A,B,← mul_div_assoc,← sub_div]
    apply div_pos _ (by positivity)
    have b := (le_abs_self _).trans ((show |x 1| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x 1).trans hx.2.2)
    linarith [mul_le_mul v.right b (hx.1 1) (by norm_num),hx.2.1]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ a
  rw [pixels eq]
  exact mul_nonneg (sub_nonneg.mpr h) (div_nonneg (hx.1 1) (by positivity))

def pair (e v r : ℝ) : Space 2 :=
  WithLp.toLp 2 ![(1+e)*(1+v*r),(1+e)*r]

theorem admissible (he : e ∈ Set.Icc (0:ℝ) (1/64)) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) (65/256))
    (p : 0 ≤ r) (q : r ≤ 1/8) : Valid 0 (pair e v r) := by
  have a := he.1
  have b := hv.1
  have c : (1+e)*(1+v*r) ≤ 4/3 := by
    have j := mul_le_mul hv.2 q p (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left j (show 0 ≤ 1+e by positivity),he.2]
  have d : (1+e)*r ≤ 1/2 := by nlinarith [mul_le_mul he.2 q p (by norm_num)]
  have l : 1 ≤ (1+e)*(1+v*r) := one_le_mul_of_one_le_of_one_le (by linarith)
    (le_add_of_nonneg_right (by positivity))
  refine ⟨?_,l,?_⟩
  · intro i
    fin_cases i <;> simp [pair] <;> positivity
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two,pair]
    nlinarith [show 0 ≤ (1+e)*r by positivity]

theorem equal (he : 0 ≤ e) (hf : 0 ≤ f) (g : flux e l t-flux f l s = (f-e)*r) :
    (camera 1 e l).op t (pair e (flux f l s) r) =
      (camera 1 f l).op s (pair f (flux e l t) r) := by
  apply ext_inner_left ℝ
  intro w
  rw [projection,projection]
  simp [pair,A,B,mul_div_cancel_left₀ _ (show 1+e ≠ 0 by positivity),
    mul_div_cancel_left₀ _ (show 1+f ≠ 0 by positivity)]
  linarith [congrArg (fun z => z*w 0) g]

#print axioms pixels
#print axioms monotone
#print axioms admissible
#print axioms equal
end
end Passive.Ellipse.Two
