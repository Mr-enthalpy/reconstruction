import Passive.DiskOnset

namespace Passive.Long
noncomputable section
open Real Ellipse Ellipse.Rim
variable {a b t ρ : ℝ}

def onset (a b : ℝ) := π*cayley b/(2*Period.K (√(1-(cayley a/cayley b)^2)))
def limitValue (a b : ℝ) := π*Period.K (cayley a/cayley b)/Period.K (√(1-(cayley a/cayley b)^2))

theorem exact_plateau (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (l : 0 ≤ t) (u : t ≤ 1) :
    1 < onset a b ∧ Q a b 0 = limitValue a b ∧
    (Q a b t = limitValue a b ↔ t*onset a b ≤ 1) ∧
    (1 < t*onset a b → limitValue a b < Q a b t) := by
  let I : Segment 0 := ⟨a,b,ab,⟨le_rfl,by norm_num,lo,by linarith⟩,
    ⟨le_rfl,by norm_num,lo.trans ab.le,by linarith⟩⟩
  have h : limitValue a b = I.rim.V := I.rim.elliptic.symm
  rw [h]
  exact ⟨I.rim.threshold_gt I.small_radius,I.disk_zero hi,I.exact_onset hi l u,
    I.after_onset hi u⟩

theorem equation2_plateau (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (r : 1 ≤ ρ) :
    (Q a b (1/ρ) = limitValue a b ↔ onset a b ≤ ρ) ∧
    (ρ < onset a b → limitValue a b < Q a b (1/ρ)) := by
  have p := zero_lt_one.trans_le r
  obtain ⟨_,_,h,g⟩ := exact_plateau lo ab hi (by positivity : 0 ≤ 1/ρ) ((div_le_one p).mpr r)
  rw [div_mul_eq_mul_div,one_mul,div_le_one p] at h
  rw [div_mul_eq_mul_div,one_mul,one_lt_div p] at g
  exact ⟨h,g⟩

#print axioms exact_plateau
#print axioms equation2_plateau
end
end Passive.Long
