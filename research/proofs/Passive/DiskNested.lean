import Passive.DiskDual

namespace Passive.Long
noncomputable section
open Ellipse.Rim Real
variable {a b : ℝ}

theorem nested_step (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ onset c d = onset a b ∧
      limitValue c d = 2*limitValue a b := by
  have r : Box a := ⟨l,by linarith⟩
  have s : Box b := ⟨l.trans h.le,by linarith⟩
  have p := cayley_one r
  have g := lt_of_not_ge fun z => h.not_ge ((cayley_le s r).mp z)
  have f : cayley b ≤ 3 := by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-b)]
    linarith
  have i := sq_sqrt (show 0 ≤ cayley b*cayley a by nlinarith)
  have v := sqrt_nonneg (cayley b*cayley a)
  have x : cayley a < √(cayley b*cayley a) := by nlinarith
  have y : √(cayley b*cayley a) < (cayley b+cayley a)/2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr g)]
  have z : (cayley b+cayley a)/2 < cayley b := by linarith
  obtain ⟨m,j⟩ := Warp.back ⟨p.trans x.le,(y.trans z).le.trans f⟩
  obtain ⟨n,k⟩ := Warp.back ⟨(p.trans x.le).trans y.le,z.le.trans f⟩
  refine ⟨_,_,?_,?_,?_,dual_step l h u j k⟩
  · exact lt_of_not_ge fun e => x.not_ge (j ▸ (cayley_le m r).mpr e)
  · exact lt_of_not_ge fun e => y.not_ge (by simpa only [j,k] using (cayley_le n m).mpr e)
  · exact lt_of_not_ge fun e => z.not_ge (by simpa only [k] using (cayley_le s n).mpr e)

theorem nested (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) (n : ℕ) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ onset c d = onset a b ∧
      limitValue c d = 2^n*limitValue a b := by
  induction n with
  | zero => exact ⟨a,b,le_rfl,h,le_rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨c,d,j,k,m,g,f⟩ := ih
    obtain ⟨s,t,v,w,x,y,z⟩ := nested_step (l.trans j) k (m.trans u)
    exact ⟨s,t,j.trans v.le,w,x.le.trans m,y.trans g,by rw [z,f,pow_succ]; ring⟩

theorem same_onset_pair :
    onset (1/9) (9/73) = onset 0 (9/41) ∧
    limitValue (1/9) (9/73) = 2*limitValue 0 (9/41) := by
  apply dual_step <;> norm_num [cayley]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]
  norm_num

theorem unbounded_same_onset (l : 0 ≤ a) (h : a < b) (u : b ≤ 1/4) (L : ℝ) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ onset c d = onset a b ∧ L < limitValue c d := by
  let I : Ellipse.Rim := ⟨a,b,l,h,by linarith⟩
  have p : 0 < limitValue a b := by
    rw [show limitValue a b = I.V from I.elliptic.symm]
    exact lt_of_lt_of_le (neg_pos.mpr (log_neg I.pos (by linarith [I.half]))) I.energy_floor
  obtain ⟨n,k⟩ := pow_unbounded_of_one_lt (L/limitValue a b) (by norm_num : (1:ℝ) < 2)
  obtain ⟨c,d,x,y,z,e,f⟩ := nested l h u n
  exact ⟨c,d,x,y,z,e,by rw [f]; exact (div_lt_iff₀ p).mp k⟩

#print axioms unbounded_same_onset

#print axioms nested_step
#print axioms nested
#print axioms same_onset_pair
end
end Passive.Long
