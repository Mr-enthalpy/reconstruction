import Passive.DiskInverse

namespace Passive.Long
noncomputable section
open Ellipse.Rim Real
variable {a b c d : ℝ}

theorem wide (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) :
    Q a b (3/5) = limitValue a b := by
  have r : Box a := ⟨l,by linarith⟩
  have s : Box b := ⟨l.trans h.le,by linarith⟩
  have p := Period.agm_box (zero_lt_one.trans_le (cayley_one r)) ((cayley_le r s).mpr h.le)
  have k : cayley b ≤ 5/3 := by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-b)]
    linarith
  apply (exact_plateau l h u (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num)).2.2.1.mpr
  rw [onset_agm l h u]
  linarith [p.2]

/-- The second ratio depends on the two specified candidates. -/
theorem two_ratios (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4)
    (p : 0 ≤ c) (j : c < d) (q : d ≤ 1/4) :
    let r := min (onset a b) (onset c d)
    (Q a b (3/5) = Q c d (3/5) ∧ Q a b (1/r) = Q c d (1/r)) ↔ a = c ∧ b = d := by
  intro r
  rw [wide l h u,wide p j q]
  constructor
  · rintro ⟨v,g⟩
    have x := (exact_plateau l h u (t := 0) le_rfl zero_le_one).1
    have y := (exact_plateau p j q (t := 0) le_rfl zero_le_one).1
    have z : 1 ≤ r := le_min x.le y.le
    have i := (equation2_plateau l h u z).1
    have k := (equation2_plateau p j q z).1
    rw [g,v,k] at i
    apply (identify_interval l h u p j q).mp
    refine ⟨v,?_⟩
    rcases le_total (onset a b) (onset c d) with e|e
    · exact le_antisymm e ((i.mpr (le_min le_rfl e)).trans (min_le_left ..))
    · exact le_antisymm ((i.mp (le_min e le_rfl)).trans (min_le_right ..)) e
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

#print axioms two_ratios
end
end Passive.Long
