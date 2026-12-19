import Passive.OvalTwo

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Core Set
variable (F : Family) {e f : ℝ} {Θ : Type} {η : Θ → ℝ}

theorem two_contact (he : e ∈ Icc (0:ℝ) (1/64)) (hf : f ∈ Icc (0:ℝ) (1/64))
    (ord : e < f) (touch : flux f F.l F.a ≤ flux e F.l F.b) :
    ∃ (t : Ratios F.a F.b) (x y : Space 2), Valid 0 x ∧ Valid 0 y ∧
      (camera 1 e F.l).op t x = (camera 1 f F.l).op F.a y ∧
      min (F.b-F.a) ((f-e)/9) ≤ t.val-F.a := by
  let v := flux f F.l F.a
  let u := min (flux e F.l F.b) (v+(f-e)/8)
  let c := 1+F.l*e
  have dp := sub_pos.mpr ord
  have cp : 0 < c := by unfold c; linarith [mul_nonneg F.p he.1]
  have ch : c ≤ 65/64 := by unfold c; linarith [mul_le_of_le_one_left he.1 F.q,he.2]
  have m : flux e F.l F.a ≤ v := by
    unfold v flux
    linarith [mul_nonneg (mul_nonneg F.p dp.le) F.lo]
  have low : v ≤ u := le_min touch (by linarith)
  have high : u ≤ v+(f-e)/8 := min_le_right ..
  have t0 : F.a ≤ u/c := by
    rw [le_div_iff₀ cp,mul_comm]
    exact m.trans low
  have t1 : u/c ≤ F.b := by
    rw [div_le_iff₀ cp,mul_comm]
    exact min_le_left ..
  let t : Ratios F.a F.b := ⟨u/c,t0,t1⟩
  have eq : flux e F.l t = u := mul_div_cancel₀ u cp.ne'
  let r := (u-v)/(f-e)
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr low) dp.le
  have rq : r ≤ 1/8 := (div_le_iff₀ dp).mpr (by linarith)
  have z := scaled hf.1 hf.2 F.lo (F.ab.le.trans F.hi) F.p F.q
  have w := F.band he t
  have g : flux e F.l t-v=(f-e)*r := by rw [eq]; exact (mul_div_cancel₀ _ dp.ne').symm
  refine ⟨t,_,_,Two.admissible he ⟨z.left,z.right⟩ rp rq,
    Two.admissible hf ⟨w.left,w.right⟩ rp rq,Two.equal he.1 hf.1 g,?_⟩
  change _ ≤ u/c-F.a
  rw [le_sub_iff_add_le,le_div_iff₀ cp]
  apply le_min
  · change _ ≤ c*F.b
    rw [mul_comm c]
    have j := min_le_left (F.b-F.a) ((f-e)/9)
    exact mul_le_mul_of_nonneg_right (by linarith) cp.le
  · rw [add_mul]
    have a := mul_le_mul_of_nonneg_right (min_le_right (F.b-F.a) ((f-e)/9)) cp.le
    change c*F.a ≤ v at m
    linarith [mul_le_mul_of_nonneg_left ch dp.le]

theorem two_only (he : e ∈ Icc (0:ℝ) (1/64)) (hf : f ∈ Icc (0:ℝ) (1/64))
    (order : e ≤ f) (t s : Ratios F.a F.b) (x y : Space 2)
    (hx : Valid 0 x) (hy : Valid 0 y)
    (eq : (camera 1 e F.l).op t x = (camera 1 f F.l).op s y) :
    (e = f ∧ t.val = s.val) ∨ (e < f ∧ flux f F.l F.a ≤ flux e F.l F.b) := by
  have z := Two.monotone he.1 order (F.band hf s) hx eq
  have cp : 0 < 1+F.l*e := by linarith [mul_nonneg F.p he.1]
  rcases order.eq_or_lt with a|a
  · subst f
    have r := Two.monotone he.1 le_rfl (F.band he t) hy eq.symm
    exact Or.inl ⟨rfl,mul_left_cancel₀ cp.ne' (le_antisymm r z)⟩
  · refine Or.inr ⟨a,?_⟩
    exact (mul_le_mul_of_nonneg_left s.property.1
      (by linarith [mul_nonneg F.p hf.1] : 0 ≤ 1+F.l*f)).trans
        (z.trans (mul_le_mul_of_nonneg_left t.property.2 cp.le))

#print axioms two_contact
#print axioms two_only
end
end Passive.Ellipse.Family
