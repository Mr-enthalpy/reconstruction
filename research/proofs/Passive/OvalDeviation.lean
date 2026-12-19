import Passive.OvalDiameter

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Core Set
variable {Θ : Type} (F : Family) {η : Θ → ℝ} {d k : ℕ} {ε Δ e f : ℝ}

theorem variation (he : 0 ≤ e) (hf : 0 ≤ f) (t : Ratios F.a F.b) (x : Space (d+1)) :
    ‖(camera d e F.l).op t x-(camera d f F.l).op t x‖ ≤ 3*|e-f| *‖x‖ := by
  have ae : 0 < 1+e := by positivity
  have af : 0 < 1+f := by positivity
  let w := leftPath d x - embed Fin.succ x + ((F.l-1)*t.val) • embed Fin.castSucc x
  have eq : (camera d e F.l).op t x-(camera d f F.l).op t x =
      ((e-f)/((1+e)*(1+f))) • w := by
    rw [equation23,equation23]
    ext i
    simp only [w,flux,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp
    ring
  have h : |(F.l-1)*t.val| ≤ 1 := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr F.q),abs_of_nonneg (F.lo.trans t.property.1)]
    nlinarith [mul_nonneg F.p (F.lo.trans t.property.1),t.property.2,F.hi]
  have b : ‖w‖ ≤ 3*‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,embed_norm (Fin.castSucc_injective _)]
    have m := norm_sub_le (leftPath d x) (embed Fin.succ x)
    rw [embed_norm (Fin.succ_injective _)] at m
    linarith [left_norm x,mul_le_mul_of_nonneg_right h (norm_nonneg x)]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos ae af)]
  have r : 1 ≤ (1+e)*(1+f) := by nlinarith
  exact (mul_le_mul (div_le_self (abs_nonneg _) r) b (norm_nonneg _) (abs_nonneg _)).trans_eq
    (by ring)

theorem sandwich (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (b : spread η Δ)
    (θ : Θ) (d k : ℕ) (ε : ℝ) :
    F.reading (η θ) (d+2) k ε ≤ F.jointRisk η d k ε ∧
    F.jointRisk η d k ε ≤ F.reading (η θ) (d+2) k (ε+6*Δ) := by
  constructor
  · apply le_csInf ⟨_,prior F.ab.le⟩
    rintro r ⟨hr,A,D,hD⟩
    apply risk_le
    refine ⟨hr,A,D,?_⟩
    rintro z t ⟨y,⟨ht,_,x,hx,g⟩,l⟩
    exact hD z t ⟨y,⟨ht,θ,x,hx,g⟩,l⟩
  · have ne : Near (F.cameras η d) θ F.a F.b 3 Δ := by
      intro φ t x
      exact (F.variation (a φ).1 (a θ).1 t x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b.1 φ θ) (by norm_num : (0:ℝ) ≤ 3)) (norm_nonneg _))
    have dp := (abs_nonneg _).trans (b.1 θ θ)
    apply le_csInf ⟨_,prior F.ab.le⟩
    rintro r ⟨hr,A,D,hD⟩
    apply risk_le
    refine ⟨hr,A,D,?_⟩
    rintro z t ⟨y,obs,l⟩
    obtain ⟨x,hx,g⟩ := nominal ne (by norm_num) dp obs
    rw [show (2:ℝ)*3=6 by norm_num] at g
    exact hD z t ⟨y,⟨obs.1,(),x,hx,g⟩,l⟩

#print axioms variation
#print axioms sandwich
end
end Passive.Ellipse.Family
