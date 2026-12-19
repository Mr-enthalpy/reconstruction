import Passive.OvalVolume
import Passive.ArcEnergy

namespace Passive.Oval
noncomputable section
open Charge Arc MeasureTheory Real
open scoped ComplexConjugate
variable {a b t η : ℝ}

def stretch (η : ℝ) (z : ℂ) := z + η * conj z

def outer (η : ℝ) : C(Charge.Angle, ℂ) := ⟨fun u => stretch η (arcY u),by unfold stretch; fun_prop⟩

theorem distances (hl : 0 ≤ η) (z w : ℂ) :
    (1-η)*‖z-w‖ ≤ ‖stretch η z - stretch η w‖ := by
  rw [show stretch η z - stretch η w = z-w - (-(η:ℂ) * conj (z-w)) by
    unfold stretch; rw [map_sub]; ring]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,Complex.norm_conj]
  exact le_of_eq (by ring)

theorem separated (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/2)
    (hl : 0 ≤ η) (hu : η < 1) (u v : Charge.Angle) :
    (1-η)*(1/2) ≤ ‖arcX a b u - outer η v‖ := by
  let r := -point a b u / (1+η)
  have he : arcX a b u = stretch η (r:ℂ) := by
    change -(point a b u:ℂ) = _
    rw [stretch,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_add,
      ← Complex.ofReal_neg]
    congr 1
    unfold r
    field_simp
    ring
  have hr : ‖(r:ℂ)‖ ≤ 1/2 := by
    have p := lo.trans (inside ab u).1
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold r
    rw [abs_div,abs_neg,abs_of_nonneg p,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith [(inside ab u).2]
  have norm : ‖arcY v‖ = 1 := by simp [arcY,unitCircle,Complex.norm_exp]
  rw [he]
  apply le_trans _ (distances hl (r:ℂ) (arcY v))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu.le)
  rw [norm_sub_rev]
  exact le_trans (by linarith : (1:ℝ)/2 ≤ ‖arcY v‖ - ‖(r:ℂ)‖) (norm_sub_norm_le _ _)

theorem cross_bound (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/2)
    (hl : 0 ≤ η) (hu : η < 1) (p : Laws Charge.Angle) (m : ℕ) :
    part (arcX a b) (outer η) m p ≤ -log ((1-η)*(1/2)) := by
  have h := sub_pos.mpr hu
  have g (z : Charge.Angle × Charge.Angle) : kernel (arcX a b) (outer η) m z ≤ -log ((1-η)*(1/2)) :=
    neg_le_neg (log_le_log (by positivity)
      ((separated lo ab hi hl hu z.1 z.2).trans (le_max_right _ _)))
  have u := integral_mono (μ := (p.1.prod p.2 : Measure (Charge.Angle × Charge.Angle)))
    ((kernel (arcX a b) (outer η) m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) (show _ ≤ fun _ => _ from g)
  simpa [measureReal_def,part] using u

theorem self_bound (hl : 0 ≤ η) (hu : η < 1) (p : Laws Charge.Angle) (m : ℕ) :
    part (outer η) (outer η) m p ≤ part arcY arcY m p - log (1-η) := by
  have h := sub_pos.mpr hu
  have g (z : Charge.Angle × Charge.Angle) : kernel (outer η) (outer η) m z ≤
      kernel arcY arcY m z - log (1-η) := by
    change cap m (stretch η (arcY z.1)) (stretch η (arcY z.2)) ≤
      cap m (arcY z.1) (arcY z.2) - log (1-η)
    unfold cap
    rw [show ∀ x y : ℝ, -x - y = -(y+x) by intros; ring,
      ← log_mul h.ne' (ne_of_gt ((exp_pos _).trans_le (le_max_left ..)))]
    apply neg_le_neg
    apply log_le_log (mul_pos h ((exp_pos _).trans_le (le_max_left ..)))
    rw [mul_max_of_nonneg _ _ h.le]
    exact max_le_max (mul_le_of_le_one_left (exp_pos _).le (by linarith)) (distances hl _ _)
  let μ : Measure (Charge.Angle × Charge.Angle) := p.1.prod p.2
  have int (x : C(Charge.Angle,ℂ)) : Integrable (kernel x x m) μ :=
    (kernel x x m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have u := integral_mono (μ := μ) (int (outer η)) ((int arcY).sub (integrable_const _)) g
  simp only [Pi.sub_apply] at u
  rw [integral_sub (int arcY) (integrable_const _)] at u
  simpa [measureReal_def,μ,part] using u

/-- Dilation doubles distances. Even after truncation this cannot increase
the logarithmic self-energy. -/
theorem half_interval (a b : ℝ) (p : Laws Charge.Angle) (m : ℕ) :
    part (arcX a b) (arcX a b) m p ≤ part (arcX (a/2) (b/2)) (arcX (a/2) (b/2)) m p := by
  let X := arcX a b
  let Y := arcX (a/2) (b/2)
  have e (x : Charge.Angle) : X x = 2*Y x := by
    change -(point a b x:ℂ) = 2 * -(point (a/2) (b/2) x:ℂ)
    unfold point
    push_cast
    ring
  let μ : Measure (Charge.Angle × Charge.Angle) := p.1.prod p.2
  have i (f : C(Charge.Angle,ℂ)) : Integrable (kernel f f m) μ :=
    (kernel f f m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono (i X) (i Y)
  intro z
  change cap m (X z.1) (X z.2) ≤ cap m (Y z.1) (Y z.2)
  unfold cap
  apply neg_le_neg
  apply log_le_log ((exp_pos _).trans_le (le_max_left ..))
  apply max_le_max le_rfl
  rw [e,e,← mul_sub,norm_mul,Complex.norm_ofNat]
  linarith [norm_nonneg (Y z.1-Y z.2)]

theorem finite (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/2)
    (hl : 0 ≤ η) (hu : η < 1) (ht : 0 ≤ t) (hv : t ≤ 1) :
    ∃ B, feasible (arcX a b) (outer η) t B := by
  obtain ⟨p,U,V,W,_,g⟩ := all_masses (a := a/2) (b := b/2)
    (by linarith) (by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨mix t U (-log ((1-η)*(1/2))) (W-log (1-η)),p,fun m =>
    mix_mono ht hv ((half_interval _ _ _ _).trans (g m).1) (cross_bound lo ab hi hl hu p m) ?_⟩
  exact (self_bound hl hu _ _).trans (sub_le_sub (g m).2.2 le_rfl)

#print axioms separated
#print axioms finite
end
end Passive.Oval
