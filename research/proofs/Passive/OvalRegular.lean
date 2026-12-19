import Passive.OvalCamera

namespace Passive.Ellipse
noncomputable section
open Sensor Kernel Real Boundary Split
variable {d : ℕ} {e s : ℝ}

theorem raw_size (h : Range e s) (d : ℕ) :
    1 ≤ ‖Arc.raw (d+2) e s‖ ∧ ‖Arc.raw (d+2) e s‖ ≤ 2 := by
  constructor
  · have z := PiLp.norm_apply_le (Arc.raw (d+2) e s) 0
    simpa [Arc.raw,p] using z
  · nlinarith [raw_sq h (d+2)]

theorem raw_response (h : Range e s) {x : Space (d+1)} (hx : Valid 0 x) :
    1/4 ≤ inner ℝ (Arc.raw (d+2) e s) (embed Fin.castSucc x) := by
  let w := Arc.raw (d+2) e s
  let v := Sensor.source (0 : Fin (d+2))
  have dot : inner ℝ w v = 1 := by
    simp [w,v,Sensor.source,EuclideanSpace.inner_single_right,Arc.raw,p]
  have tail : ‖w-v‖ ≤ 3/8 := by
    have eq : ‖w-v‖^2 = ‖w‖^2-1 := by
      rw [norm_sub_sq_real,dot,show ‖v‖ = 1 from source_norm _]
      ring
    nlinarith [show ‖w‖^2 ≤ 9/8 from raw_sq h _]
  let y := embed Fin.castSucc x
  have yn : ‖y‖ ≤ 2 := (embed_norm (Fin.castSucc_injective _) x).trans_le hx.2.2
  have zero : inner ℝ v y = x 0 := by
    change inner ℝ (Sensor.source 0) (embed Fin.castSucc x) = _
    simp [Sensor.source,EuclideanSpace.inner_single_left]
    exact embed_apply (Fin.castSucc_injective _) x 0
  have u := (abs_real_inner_le_norm (w-v) y).trans
    (mul_le_mul tail yn (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,zero] at u
  change 1/4 ≤ inner ℝ w y
  linarith [(abs_le.mp u).1,hx.2.1]

namespace Family
variable (F : Family) (h : e ∈ Set.Icc (0:ℝ) (1/64))

theorem band (h : e ∈ Set.Icc (0:ℝ) (1/64)) (t : Ratios F.a F.b) :
    Range e (flux e F.l t) :=
  scaled h.1 h.2 (F.lo.trans t.property.1) (t.property.2.trans F.hi) F.p F.q

include h in
theorem gain_bounds : 1/2 ≤ (1+F.l*e)/(1+e) ∧ (1+F.l*e)/(1+e) ≤ 1 := by
  have r : 0 < 1+e := by linarith [h.1]
  rw [le_div_iff₀ r,div_le_iff₀ r]
  constructor <;> nlinarith [mul_nonneg F.p h.1,h.2,mul_le_of_le_one_left h.1 F.q]

include h in
theorem stable (t : Ratios F.a F.b) (x : Space (d+1)) :
    ‖x‖ ≤ 2*‖(camera d e F.l).op t x‖ ∧ ‖(camera d e F.l).op t x‖ ≤ 2*‖x‖ := by
  let v := embed Fin.succ x
  let y := e • leftPath d x + flux e F.l t • embed Fin.castSucc x
  have a := F.band h t
  have b : ‖y‖ ≤ 3/10*‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg h.1,norm_smul_of_nonneg a.left,embed_norm (Fin.castSucc_injective _)]
    linarith [mul_le_mul h.2 (left_norm x) (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right a.right (norm_nonneg x),norm_nonneg x]
  have low : ‖v‖ ≤ ‖v+y‖ + ‖y‖ := by simpa using norm_sub_le (v+y) y
  have m : ‖v‖ = ‖x‖ := embed_norm (Fin.succ_injective _) _
  have p : 0 < 1+e := by linarith [h.1]
  rw [equation23,norm_smul_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    ← mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  change ‖x‖*(1+e) ≤ 2*‖v+y‖ ∧ ‖v+y‖ ≤ 2*‖x‖*(1+e)
  constructor <;> nlinarith [norm_add_le v y,mul_nonneg (norm_nonneg x) h.1,
    mul_le_mul_of_nonneg_left h.2 (norm_nonneg x),norm_nonneg x]

def unitRay (d : ℕ) (e : ℝ) (t : Ratios F.a F.b) : Space (d+2) :=
  let w := Arc.raw (d+2) e (flux e F.l t)
  (‖w‖)⁻¹ • w

include h in
theorem regular (d : ℕ) :
    Regular 0 (camera d e F.l) (F.unitRay d e) ((F.b-F.a)/8) 2 := by
  have un (t : Ratios F.a F.b) : ‖F.unitRay d e t‖ = 1 := by
    have p : 0 < ‖Arc.raw (d+2) e (flux e F.l t)‖ :=
      zero_lt_one.trans_le (raw_size (F.band h t) d).1
    simp only [unitRay,norm_smul_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']
  have ann (t : Ratios F.a F.b) (x : Space (d+1)) :
      inner ℝ (F.unitRay d e t) ((camera d e F.l).op t x) = 0 := by
    simp only [unitRay,real_inner_smul_left,annihilate,mul_zero]
  have j := F.gain_bounds h
  have r : 0 ≤ (1+F.l*e)/(1+e) := by linarith [j.1]
  refine ⟨by linarith [F.ab],by norm_num,by linarith [F.ab],by linarith [F.lo,F.hi],
    ?_,fun t x => (F.stable h t x).2,un,ann,?_,?_⟩
  · intro x
    simp only [camera,LinearMap.smul_apply,norm_smul_of_nonneg r,embed_norm (Fin.castSucc_injective _)]
    exact mul_le_mul_of_nonneg_right (by linarith [j.2]) (norm_nonneg x)
  · intro t x hx
    have a := F.band h t
    have b := raw_size a d
    refine le_trans ?_ (le_abs_self _)
    simp only [camera,unitRay,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
      inv_mul_eq_div]
    rw [← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans_le b.1)]
    exact (mul_le_mul (by linarith [F.lo,F.hi] : (F.b-F.a)/8 ≤ 1/32)
      b.2 (norm_nonneg _) (by norm_num)).trans
        ((by norm_num : (1:ℝ)/32*2 ≤ 1/2*(1/4)).trans
          (mul_le_mul j.1 (raw_response a hx) (by norm_num) r))
  · intro t
    exact bounded_inverse rfl (fun x => (F.stable h t x).1) (un t) (ann t)

#print axioms stable
#print axioms regular
end Family
end
end Passive.Ellipse
