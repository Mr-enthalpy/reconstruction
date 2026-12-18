import Passive.DiskTaylor

namespace Passive.DiskWindow
noncomputable section
open Sensor Kernel Leak Long
variable {c t : ℝ} {d : ℕ}

def camera (d : ℕ) (c : ℝ) : Camera d (d+1) :=
  ⟨embed Fin.succ + c • embed Fin.castSucc,embed Fin.castSucc + c • embed Fin.succ⟩

def ratio (c t : ℝ) := (c+t)/(1+c*t)

theorem squeezed (hc : 0 ≤ c) (hu : c < 1) (ht : 0 ≤ t) (ht' : t < 1) :
    c ≤ ratio c t ∧ ratio c t < 1 := by
  have p : 0 < 1+c*t := by positivity
  rw [ratio,le_div_iff₀ p,div_lt_iff₀ p]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1-c^2 by nlinarith) ht]
  · nlinarith

theorem reduction (hc : 0 ≤ c) (ht : 0 ≤ t) (d : ℕ) :
    (camera d c).op t = (1+c*t) • (idealCamera d).op (ratio c t) := by
  have h : (1+c*t)*ratio c t = c+t := mul_div_cancel₀ _ (by positivity)
  simp only [camera,Pencil.op,idealCamera,smul_add,smul_smul,h,add_smul,one_smul]
  rw [mul_comm t c]
  abel

theorem lower (hc : 0 ≤ c) (hu : c < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (x : Space d) :
    (1-c)*(1-t)*‖x‖ ≤ ‖(camera d c).op t x‖ := by
  have r := norm_le_norm_add_norm_sub ((idealCamera d).op (ratio c t) x) (embed Fin.succ x)
  rw [show (idealCamera d).op (ratio c t) x - embed Fin.succ x =
    ratio c t • (embed Fin.castSucc x) from add_sub_cancel_left ..,
    norm_smul_of_nonneg (hc.trans (squeezed hc hu ht ht').1),
    embed_norm (Fin.succ_injective _),embed_norm (Fin.castSucc_injective _)] at r
  rw [reduction hc ht,LinearMap.smul_apply,norm_smul_of_nonneg (by positivity)]
  have h : (1+c*t)*ratio c t = c+t := mul_div_cancel₀ _ (by positivity)
  have q := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 1+c*t)
  rw [mul_add,← mul_assoc _ (ratio c t),h] at q
  linarith

theorem normal (hc : 0 ≤ c) (ht : 0 ≤ t) (x : Space d) :
    inner ℝ (geom (d+1) (ratio c t)) ((camera d c).op t x) = 0 := by
  rw [reduction hc ht,LinearMap.smul_apply,real_inner_smul_right,geom_zero,mul_zero]

def F (c : ℝ) (z : ℂ) := (z+c)/(1+c*z)

theorem denom {z : ℂ} (hc : |c| < 1) (hz : ‖z‖ = 1) : 1+(c:ℂ)*z ≠ 0 := by
  intro h
  have q : (c:ℂ)*z = -1 := by linear_combination h
  have e := congrArg norm q
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,mul_one,norm_neg,norm_one] at e
  exact hc.ne e

theorem on_circle {z : ℂ} (hc : |c| < 1) (hz : ‖z‖ = 1) : ‖F c z‖ = 1 := by
  rw [F,norm_div,div_eq_iff (norm_ne_zero_iff.mpr (denom hc hz)),one_mul]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
  have q : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  simp [Complex.normSq_apply]
  linear_combination (1-c^2)*q

theorem back {z : ℂ} (hc : |c| < 1) (hz : ‖z‖ = 1) : F (-c) (F c z) = z := by
  have e := denom (c := -c) (by rwa [abs_neg]) (on_circle hc hz)
  rw [F,div_eq_iff e,F,Complex.ofReal_neg]
  have h := denom hc hz
  linear_combination div_mul_cancel₀ (z+(c:ℂ)) h

theorem circle_image (hc : |c| < 1) :
    Set.BijOn (F c) {z | ‖z‖ = 1} {z | ‖z‖ = 1} := by
  refine ⟨fun _ hz => on_circle hc hz,?_,?_⟩
  · intro x hx y hy e
    rw [← back hc hx,e,back hc hy]
  · intro z hz
    have h : |-c| < 1 := by rwa [abs_neg]
    exact ⟨F (-c) z,on_circle h hz,by simpa only [neg_neg] using back h hz⟩

#print axioms reduction
#print axioms lower
#print axioms normal
#print axioms circle_image
end
end Passive.DiskWindow
