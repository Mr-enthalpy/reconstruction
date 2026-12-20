import Passive.Toeplitz.ToeplitzPencil

namespace Passive.Toeplitz
noncomputable section
open Real Arc Ray
variable {d : ℕ} {f g a : ℂ → ℂ} {A M D t : ℝ}

theorem cancel_last (p : Regular a) (x : Space (d+1)) (e : op p (d+1) (d+1) x = source d)
    (u : unitCircle t^(d+1) = -1) :
    let v := op p (d+1) (d+2) x
    v+spin t v = (2:ℂ) • source (d+1) := by
  intro v
  ext1 i
  change v i + unitCircle t^i.val*v i = 2*source (d+1) i
  cases i using Fin.lastCases with
  | last =>
    simp [source,EuclideanSpace.single_apply,u]
  | cast i =>
    have h : v i.castSucc = source d i := by rw [← e];rfl
    rw [h]
    cases i using Fin.cases with
    | zero => simp [source,EuclideanSpace.single_apply];ring
    | succ i => simp [source,EuclideanSpace.single_apply,Fin.castSucc_succ]

theorem approximate (p : Regular a) (s : Slope a A) (an : 0 ≤ A)
    (pd : π ≤ (d:ℝ)) (inv : Inverse (op p d d) D) :
    ∃ y, ‖y‖ ≤ D ∧ ‖source d + op p d (d+1) y‖ ≤ A*π*D/d := by
  obtain ⟨t,u,c⟩ := half_turn pd
  cases d with
  | zero => norm_num at pd; exact (pi_pos.not_ge pd).elim
  | succ d =>
    obtain ⟨x,e,h⟩ := inv (source d)
    rw [source_norm,mul_one] at h
    let T := op p (d+1) (d+2)
    let y := (-(2:ℂ)⁻¹) • (x+spin t x)
    refine ⟨y,?_,?_⟩
    · unfold y
      rw [norm_smul,norm_neg,norm_inv,Complex.norm_ofNat]
      linarith [norm_add_le x (spin t x),spin_norm t x]
    have b : T (spin t x)-spin t (T x) = (-2:ℂ) • (source (d+1)+T y) := by
      have k : T x+spin t (T x) = (2:ℂ) • source (d+1) := cancel_last p x e u
      rw [show spin t (T x) = (2:ℂ) • source (d+1)-T x by rw [← k];abel]
      unfold y
      rw [map_smul,map_add,smul_add,smul_smul,show (-2:ℂ)* -2⁻¹ = 1 by norm_num,
        one_smul,neg_smul]
      abel
    have j := commute p s t x (d+2)
    change ‖T (spin t x)-spin t (T x)‖ ≤ _ at j
    rw [b,norm_smul,norm_neg,Complex.norm_ofNat] at j
    have r := j.trans (mul_le_mul (mul_le_mul_of_nonneg_left c an) h (norm_nonneg _) (by positivity))
    change ‖source (d+1)+T y‖ ≤ _
    rw [show A*(2*π/((d+1:ℕ):ℝ))*D = 2*(A*π*D/((d+1:ℕ):ℝ)) by ring] at r
    linarith

theorem outer_solve (p : Regular f) (q : Regular g) (z : ℂ)
    (mg : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ M)
    (s : Slope (mix f g z) A) (an : 0 ≤ A) (pd : π ≤ (d:ℝ))
    (inv : Inverse (op (mixed p q z) d d) D) :
    (pencil p q d).outer (1+M*D) (A*π*D/d) z := by
  obtain ⟨y,h,r⟩ := approximate (mixed p q z) s an pd inv
  refine ⟨y,?_,by rw [pencil_apply];exact r⟩
  have mn := (norm_nonneg _).trans (mg _ norm_one)
  apply (upper q mg y (d+1)).trans
  linarith [mul_le_mul_of_nonneg_left h mn]

#print axioms outer_solve
end
end Passive.Toeplitz
