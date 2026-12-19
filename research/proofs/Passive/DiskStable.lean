import Passive.DiskMagnitude
import Passive.DiskFiniteBlind
import Passive.DiskNested

namespace Passive.Long
noncomputable section
open Real Ellipse Rim
variable {a b c d : ℝ}

private theorem ordered_bound (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) (w : radius a b ≤ radius c d) :
    max |a-c| |b-d| ≤ 2*|Q a b 1-Q c d 1| + 41/18*|Q a b (3/5)-Q c d (3/5)| := by
  let I : Rim := ⟨a,b,l,h,by linarith⟩
  let J : Rim := ⟨c,d,p,j,by linarith⟩
  have k : 0 < radius a b := I.pos
  have z : radius c d ≤ 1/4 := (radius_range p j.le J.hi).2.trans q
  have m : radius c d-radius a b ≤ (I.V-J.V)*radius c d := relative (I := I) (J := J) w
  have f : 0 ≤ I.V-J.V := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr w).trans m) J.pos
  have g := scaled_cosh k w (amplitude l h u) (amplitude p j q) m f
  have v := m.trans (mul_le_mul_of_nonneg_left z f)
  rw [wide l h u,wide p j q,show limitValue a b = I.V from I.elliptic.symm,
    show limitValue c d = J.V from J.elliptic.symm,abs_of_nonneg f]
  obtain ⟨e₁,e₂⟩ := short_identity l h u
  obtain ⟨d₁,d₂⟩ := short_identity p j q
  apply max_le
  · have y := component_bound ⟨l,h.le.trans u⟩ ⟨p,j.le.trans q⟩ (by linarith) e₁ d₁
    rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr w)] at y
    linarith
  · have y := component_bound ⟨l.trans h.le,u⟩ ⟨p.trans j.le,q⟩ (by linarith) e₂ d₂
    rw [show 1-radius c d-(1-radius a b) = -(radius c d-radius a b) by ring,
      abs_neg,abs_of_nonneg (sub_nonneg.mpr w)] at y
    linarith

theorem fixed_stable (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) :
    max |a-c| |b-d| ≤ 2*|Q a b 1-Q c d 1| + 41/18*|Q a b (3/5)-Q c d (3/5)| := by
  rcases le_total (radius a b) (radius c d) with w|w
  · exact ordered_bound l h u p j q w
  rw [abs_sub_comm a,abs_sub_comm b,abs_sub_comm (Q a b 1),abs_sub_comm (Q a b (3/5))]
  exact ordered_bound p j q l h u w

#print axioms fixed_stable
end
end Passive.Long
