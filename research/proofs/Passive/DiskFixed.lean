import Passive.DiskCompare

namespace Passive.Long
noncomputable section
open Real Ellipse Rim
variable {a b c d : ℝ}

theorem short_identity (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) :
    radius a b * cosh (Q a b 1) = 1+(1+radius a b)*cayley a ∧
    radius a b * cosh (Q a b 1) = 1+(1-radius a b)*cayley b := by
  have m : 1 ≤ (2+a+b)/(b-a) := (one_le_div (by linarith)).mpr (by linarith)
  rw [show Q a b 1 = Exterior.height ((2+a+b)/(b-a)) by simp [Q,Exterior.endpoint],
    (Exterior.inverse m).2,radius,cayley,cayley]
  have p := sep l (by linarith) (l.trans h.le) (by linarith)
  have q : 0 < b-a := by linarith
  have r : 0 < 1-a := by linarith
  have s : 0 < 1-b := by linarith
  constructor <;> field_simp [p.ne'] <;> linear_combination 2 * (mul_inv_cancel₀ p.ne')

theorem fixed_pair (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) :
    (Q a b 1 = Q c d 1 ∧ Q a b (3/5) = Q c d (3/5)) ↔ a = c ∧ b = d := by
  rw [wide l h u,wide p j q]
  constructor
  · rintro ⟨g,v⟩
    let I : Rim := ⟨a,b,l,h,by linarith⟩
    let J : Rim := ⟨c,d,p,j,by linarith⟩
    have w : I.V = J.V := I.elliptic.trans (v.trans J.elliptic.symm)
    have r : radius a b = radius c d := by
      change I.R = J.R
      rcases le_total I.R J.R with m|m
      · linarith [comparison m]
      · linarith [comparison m]
    obtain ⟨x,y⟩ := short_identity l h u
    obtain ⟨s,t⟩ := short_identity p j q
    rw [r,g] at x y
    have e : cayley a = cayley c :=
      mul_left_cancel₀ (by linarith [show 0 < radius c d from J.pos] : 1+radius c d ≠ 0)
        (add_left_cancel (x.symm.trans s))
    have f : cayley b = cayley d :=
      mul_left_cancel₀ (by linarith [show radius c d ≤ 1/2 from J.half] : 1-radius c d ≠ 0)
        (add_left_cancel (y.symm.trans t))
    have inj {z w : ℝ} (i : Box z) (k : Box w) (m : cayley z = cayley w) : z = w :=
      le_antisymm ((cayley_le i k).mp m.le) ((cayley_le k i).mp m.ge)
    exact ⟨inj ⟨l,by linarith⟩ ⟨p,by linarith⟩ e,
      inj ⟨l.trans h.le,by linarith⟩ ⟨p.trans j.le,by linarith⟩ f⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

#print axioms fixed_pair
end
end Passive.Long
