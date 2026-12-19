import Passive.DiskInverse

namespace Passive.Long
noncomputable section
open Ellipse.Rim Real
variable {a b c d r : ℝ}

theorem move_interval (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4)
    (g : 0 < r) (i : cayley c = r*cayley a) (k : cayley d = r*cayley b) :
    limitValue c d = limitValue a b ∧ onset c d = r*onset a b := by
  constructor
  · rw [limitValue,i,k,mul_div_mul_left _ _ g.ne',limitValue]
  · rw [onset_agm p j q,onset_agm l h u,i,k,Period.scale_agm g]

theorem same_value_pair :
    limitValue (1/8) (16/65) = limitValue 0 (1/8) ∧
    onset (1/8) (16/65) = 9/7*onset 0 (1/8) := by
  apply move_interval <;> norm_num [cayley]

theorem separated_at_fixed_ratio :
    Q 0 (1/8) 0 = Q (1/8) (16/65) 0 ∧
    Q 0 (1/8) (7/9) < Q (1/8) (16/65) (7/9) := by
  obtain ⟨a,b,c,_⟩ := exact_plateau (a := 0) (b := 1/8) (t := 7/9)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_,d,_,e⟩ := exact_plateau (a := 1/8) (b := 16/65) (t := 7/9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f,g⟩ := same_value_pair
  rw [g,f] at e
  have p : onset 0 (1/8) ≤ 9/7 := by
    rw [onset_agm le_rfl (by norm_num) (by norm_num)]
    norm_num [cayley]
    exact (Period.agm_box (by norm_num) (by norm_num)).2
  rw [b,d,f,c.mpr (by linarith)]
  exact ⟨rfl,e (by linarith)⟩

#print axioms move_interval
#print axioms separated_at_fixed_ratio
end
end Passive.Long
