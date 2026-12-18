import Passive.DiskInterval

namespace Passive.DiskWindow
noncomputable section
open Sensor Kernel Split Leak Long
variable {a b c t : ℝ} {d : ℕ}

theorem response (hc : 0 ≤ c) (cu : c ≤ 1/4) (ht : 0 ≤ ratio c t)
    (tu : ratio c t ≤ 1/4) {x : Space (d+1)} (hx : Valid 0 x) :
    2/5 ≤ inner ℝ (geom (d+2) (ratio c t)) ((camera (d+1) c).slope x) := by
  have g := geom_zero (ratio c t) x
  simp only [idealCamera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_right,real_inner_smul_right] at g
  have h := geom_response ht tu hx
  simp only [idealCamera] at h
  simp only [camera,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,real_inner_smul_right]
  have p : 15/16 ≤ 1-c*ratio c t := by nlinarith
  have q := mul_le_mul p h (by norm_num) (by linarith)
  linarith [congrArg (fun y : ℝ => c*y) g]

theorem regular (hc : 0 ≤ c) (cu : c ≤ 1/4) (lo : 0 ≤ a) (ab : a < b)
    (hi : b ≤ 1/4) (top : ratio c b ≤ 1/4) (d : ℕ) :
    ∃ N : Ratios a b → Space (d+2),
      Regular 0 (camera (d+1) c) N ((b-a)/16) 4 ∧
      ∀ k, width k (curve N) = readout a b c k (d+1) := by
  have bounds (u : Ratios a b) : 0 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 1/4 :=
    ⟨lo.trans u.property.1,u.property.2.trans hi⟩
  have vals (u : Ratios a b) : 0 ≤ ratio c u ∧ ratio c u ≤ 1/4 := by
    have h := (bounds u).1
    refine ⟨by unfold ratio; positivity,le_trans (le_of_not_gt fun e => ?_) top⟩
    exact u.property.2.not_gt ((order hc (by linarith) (lo.trans ab.le) h).mp e)
  let w := fun u : Ratios a b => geom (d+2) (ratio c u)
  let N := fun u => ‖w u‖⁻¹ • w u
  have size (u) : 1 ≤ ‖w u‖ ∧ ‖w u‖ ≤ 2 :=
    Arc.size (a := 0) (b := 1/4) le_rfl le_rfl ⟨_,vals u⟩
  have unit (u) : ‖N u‖ = 1 := by
    have p := zero_lt_one.trans_le (size u).1
    unfold N
    rw [norm_smul_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']
  have ann (u : Ratios a b) (x) : inner ℝ (N u) ((camera (d+1) c).op u x) = 0 := by
    unfold N w
    rw [real_inner_smul_left,normal hc (bounds u).1,mul_zero]
  have cap (i j : Fin (d+1) → Fin (d+2)) (f : Function.Injective i) (g : Function.Injective j)
      (x : Space (d+1)) : ‖embed i x + c • embed j x‖ ≤ 2*‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [embed_norm f,norm_smul_of_nonneg hc,embed_norm g]
    nlinarith [norm_nonneg x]
  have slope := cap _ _ (Fin.castSucc_injective _) (Fin.succ_injective _)
  refine ⟨N,⟨by linarith,by norm_num,by linarith,by linarith,
    fun x => (slope x).trans (by linarith [norm_nonneg x]),?_,unit,ann,?_,?_⟩,?_⟩
  · intro u x
    simp only [camera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg (bounds u).1]
    have e := mul_le_mul (bounds u).2 (slope x) (norm_nonneg _) (by norm_num)
    linarith [cap _ _ (Fin.succ_injective _) (Fin.castSucc_injective _) x,norm_nonneg x]
  · intro u x hx
    apply le_trans _ (le_abs_self _)
    unfold N
    rw [real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ (zero_lt_one.trans_le (size u).1)]
    have e := response hc cu (vals u).1 (vals u).2 hx
    unfold w
    nlinarith [(show ‖geom (d+2) (ratio c u)‖ ≤ 2 from (size u).2)]
  · intro u
    have h (x : Space (d+1)) : ‖x‖ ≤ 2*‖(camera (d+1) c).op u x‖ := by
      have m := lower hc (by linarith) (bounds u).1 (by linarith [(bounds u).2]) x
      have l : 1/2 ≤ (1-c)*(1-(u:ℝ)) := by nlinarith [(bounds u).1,(bounds u).2]
      linarith [mul_le_mul_of_nonneg_right l (norm_nonneg x)]
    obtain ⟨B,p,q⟩ := bounded_inverse rfl h (unit u) (ann u)
    exact ⟨B,fun x => (p x).trans (by linarith [norm_nonneg x]),q⟩
  · intro k
    apply Eq.symm
    apply ray_scale
    · intro u
      exact ⟨‖w u‖⁻¹,map_smul (coords (d+2)) _ _⟩
    · intro u e
      have q : len (curve N u) = 1 := (norm_coords _).trans (unit u)
      rw [e] at q
      simp [len,E] at q

#print axioms response
#print axioms regular
end
end Passive.DiskWindow
