import Passive.Toeplitz.ToeplitzChart

namespace Passive.Toeplitz
noncomputable section
open Real Ray Set
variable {q t r v : ℝ} {k : ℕ}

def affine (q : ℝ) (u : ℂ) := (q:ℂ)+((1-q:ℝ):ℂ)*u
def align (q v : ℝ) := (v-q)/(1-q)

theorem affine_disk (p : 0 ≤ q) (l : q < 1) : MapsTo (affine q) disk disk := by
  intro u hu
  rw [disk,Metric.mem_ball,dist_zero_right] at hu ⊢
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,Complex.norm_of_nonneg p,Complex.norm_of_nonneg (sub_nonneg.mpr l.le)]
  nlinarith

theorem align_axis (l : q < 1) (v : ℝ) : affine q (align q v) = v := by
  have n : 1-(q:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr l).ne'
  unfold affine align
  push_cast
  field_simp
  ring

theorem align_le (p : 0 ≤ q) (l : q < 1) (u : v ≤ 1) : align q v ≤ v := by
  rw [align,div_le_iff₀ (sub_pos.mpr l)]
  nlinarith

theorem scale_ok (hn : 0 < k) (rp : 0 < r) (rq : r < 1)
    (p : 0 < t) (u : t ≤ v) (h : k*(v-r) ≤ r*(1-r)/2) :
    k*(t-r) ≤ r*(1-t^2) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hn
  have b : v-r ≤ (1-r)/2 := by
    by_cases m : v-r ≤ 0
    · linarith
    nlinarith
  have c : t^2 ≤ t := by nlinarith
  have e : (1-r)/2 ≤ 1-t^2 := by linarith
  exact (mul_le_mul_of_nonneg_left (show t-r ≤ v-r by linarith)
    (Nat.cast_nonneg k)).trans (h.trans (by linarith [mul_le_mul_of_nonneg_left e rp.le]))

namespace Chart
variable {G : Gauge} (H : Chart G) {τ : ℝ}

def shrink (τ q : ℝ) (z : ℂ) := ((1-τ:ℝ):ℂ)*H.φ (affine q z)

theorem shrink_di (p : 0 ≤ q) (l : q < 1) (τ : ℝ) :
    DifferentiableOn ℂ (H.shrink τ q) disk :=
  (H.di.comp (show DifferentiableOn ℂ (affine q) disk by unfold affine;fun_prop)
    (affine_disk p l)).const_mul _

theorem shrink_maps (p : 0 ≤ q) (l : q < 1) (m : τ < 1) :
    MapsTo (H.shrink τ q) disk (closure (G.region τ)) := by
  intro z hz
  apply subset_closure
  have a := H.image (affine_disk p l hz)
  change G.ρ (H.φ (affine q z)) < 1-0 at a
  change G.ρ (H.shrink τ q z) < 1-τ
  rw [shrink,G.scale _ (by linarith)]
  exact mul_lt_of_lt_one_right (by linarith) (by linarith)

#print axioms shrink_maps
end Chart
end
end Passive.Toeplitz
