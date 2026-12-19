import Passive.DiskAGM

namespace Passive.Period
noncomputable section
open Real

/-- A rational outer box for a pair with the given invariant value. -/
def Bounds (v l u r s : ℝ) : Prop :=
  ∃ a b : ℝ, v = agm a b ∧ b ≤ a ∧ l ≤ a ∧ a ≤ u ∧ r ≤ b ∧ b ≤ s

namespace Bounds
variable {v l u r s : ℝ}

theorem refineBox (h : Bounds v l u r s) (m n : ℝ) (x : 0 ≤ l) (y : 0 < r)
    (p : 0 < m) (q : 0 ≤ n) (lo : m^2 ≤ l*r) (hi : u*s ≤ n^2) :
    Bounds v ((l+r)/2) ((u+s)/2) m n := by
  obtain ⟨a,b,e,d,j,k,f,g⟩ := h
  have w := y.trans_le f
  have z := agm_step w d
  refine ⟨_,_,e.trans z.1,z.2.1,by linarith,by linarith,?_,?_⟩
  · rw [le_sqrt p.le (mul_nonneg (x.trans j) w.le)]
    exact lo.trans (mul_le_mul j f y.le (x.trans j))
  · exact sqrt_le_iff.mpr ⟨q,(mul_le_mul k g w.le (x.trans (j.trans k))).trans hi⟩

theorem result (h : Bounds v l u r s) (p : 0 < r) : r ≤ v ∧ v ≤ u := by
  obtain ⟨a,b,rfl,d,_,k,f,_⟩ := h
  have g := agm_box (p.trans_le f) d
  exact ⟨f.trans g.1,g.2.trans k⟩

end Bounds
end
end Passive.Period

namespace Passive.Long
noncomputable section
open Period Ellipse.Rim

theorem quarter_certificate :
    1.31207850121651849 < onset 0 (1/4) ∧ onset 0 (1/4) < 1.31207850121651850 := by
  have t : Bounds (onset 0 (1/4)) (5/3) (5/3) 1 1 := by
    rw [onset_agm le_rfl (by norm_num) le_rfl]
    norm_num [cayley]
    exact ⟨_,_,rfl,by norm_num,le_rfl,le_rfl,le_rfl,le_rfl⟩
  have a := t.refineBox 1.290994448735805628 1.290994448735805629
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := a.refineBox 1.311993114176953612 1.311993114176953613
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := b.refineBox 1.312078499827275439 1.312078499827275440
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := c.refineBox 1.312078501216518491 1.312078501216518493
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨l,u⟩ := d.result (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) l,lt_of_le_of_lt u (by norm_num)⟩

theorem quarter_two_sides :
    limitValue 0 (1/4) < Q 0 (1/4) (1/1.31207850121651849) ∧
    Q 0 (1/4) (1/1.31207850121651850) = limitValue 0 (1/4) :=
  ⟨(equation2_plateau le_rfl (by norm_num) le_rfl (by norm_num)).2 quarter_certificate.1,
    (equation2_plateau le_rfl (by norm_num) le_rfl (by norm_num)).1.mpr quarter_certificate.2.le⟩

#print axioms quarter_certificate
#print axioms quarter_two_sides
end
end Passive.Long
