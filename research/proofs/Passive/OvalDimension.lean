import Passive.OvalContact

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Core Set
variable (F : Family) {Θ : Type} {η : Θ → ℝ}

def exactFrame (η : Θ → ℝ) (d : ℕ) :=
  Can (Obs 0 (fun i => camera d (η i) F.l) F.a F.b 0) 0

theorem frame_iff (η : Θ → ℝ) (d : ℕ) :
    F.exactFrame η d ↔
      ∀ (i j : Θ) (t s : Ratios F.a F.b) (x y : Space (d+1)), Valid 0 x → Valid 0 y →
        (camera d (η i) F.l).op t x = (camera d (η j) F.l).op s y → t.val = s.val := by
  constructor
  · intro a i j t s x y hx hy m
    have r := necessary a _ t.val s.val (exact_obs le_rfl t.property hx i)
      (by rw [m]
          exact exact_obs le_rfl s.property hy j)
    exact le_antisymm (by linarith [r.1]) (by linarith [r.2])
  · intro a
    apply sufficient RealWindow.complete_real
    rintro z t s ⟨ht,i,x,hx,g⟩ ⟨hs,j,y,hy,r⟩
    have b := (sub_eq_zero.mp (norm_le_zero_iff.mp g)).symm.trans
      (sub_eq_zero.mp (norm_le_zero_iff.mp r))
    have w : t = s := a i j ⟨t,ht⟩ ⟨s,hs⟩ x y hx hy b
    simp [Close,w]

theorem two_iff (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) :
    F.exactFrame η 1 ↔ ∀ i j, η i < η j → flux (η i) F.l F.b < flux (η j) F.l F.a := by
  rw [frame_iff]
  constructor
  · intro h i j r
    by_contra! w
    obtain ⟨t,x,y,hx,hy,eq,p⟩ := F.two_contact (a i) (a j) r w
    have z : t.val = F.a := h i j t ⟨F.a,le_rfl,F.ab.le⟩ x y hx hy eq
    rw [z,sub_self] at p
    exact (lt_min (sub_pos.mpr F.ab) (div_pos (sub_pos.mpr r) (by norm_num))).not_ge p
  · intro h i j t s x y hx hy eq
    rcases le_total (η i) (η j) with r|r
    · exact ((F.two_only (a i) (a j) r t s x y hx hy eq).resolve_right
        (fun z => (h i j z.1).not_ge z.2)).2
    · exact ((F.two_only (a j) (a i) r s t y x hy hx eq.symm).resolve_right
        (fun z => (h j i z.1).not_ge z.2)).2.symm

theorem many_iff (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (d : ℕ) :
    F.exactFrame η (d+2) ↔ ∀ i j, η i = η j := by
  rw [frame_iff]
  constructor
  · intro h
    have u (i j : Θ) : η j ≤ η i := by
      by_contra! r
      let w := min (F.b-F.a) ((η j-η i)/9)
      have p : 0 < w := lt_min (sub_pos.mpr F.ab) (by linarith)
      have q : w ≤ F.b-F.a := min_le_left ..
      obtain ⟨x,y,hx,hy,eq⟩ := F.interval_pair (a i) (a j) r d p.le q
        (by linarith [show w ≤ (η j-η i)/9 from min_le_right ..])
      have z : F.a+w = F.a := h i j ⟨F.a+w,by constructor <;> linarith⟩
        ⟨F.a,le_rfl,F.ab.le⟩ x y hx hy eq
      linarith
    exact fun i j => le_antisymm (u j i) (u i j)
  · intro h i j t s x y hx hy eq
    rw [h j i] at eq
    have reg := F.regular (a i) (d+2)
    have m := Kernel.shift (camera (d+2) (η i) F.l) t (s.val-t.val) y
    rw [add_sub_cancel,← eq] at m
    have w := congrArg (inner ℝ (F.unitRay (d+2) (η i) t)) m
    rw [reg.normal t,inner_add_right,reg.normal t,real_inner_smul_right,zero_add] at w
    have r := reg.scale.trans_le (reg.transverse t y hy)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_right (abs_pos.mp r))).symm

#print axioms frame_iff
#print axioms two_iff
#print axioms many_iff
end
end Passive.Ellipse.Family
