import Passive.DiskBlind

namespace Passive.Long
noncomputable section
open Real Set

theorem finite_blind (S : Finset ℝ) (h : ∀ t ∈ S, t ∈ Ico (0:ℝ) 1) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y ≤ 1/4 ∧ onset 0 x < onset x y ∧
      ∀ t ∈ S, Q 0 x t = Q x y t := by
  classical
  let T := insert 0 S
  have n : T.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let t := T.max' n
  have m : t ∈ Ico (0:ℝ) 1 := by
    have e : t ∈ insert 0 S := Finset.max'_mem T n
    rcases Finset.mem_insert.mp e with e|e
    · rw [e]; exact ⟨le_rfl,zero_lt_one⟩
    exact h _ e
  obtain ⟨x,y,a,b,c,d,f⟩ := blind_window (r := 2-t) (by linarith [m.2])
  refine ⟨x,y,a,b,c,d,fun z hz => f z (h z hz).1 ?_⟩
  have l : z ≤ t := Finset.le_max' T z (Finset.mem_insert_of_mem hz)
  nlinarith [sq_nonneg (1-t),mul_le_mul_of_nonneg_right l
    (by linarith [m.2] : 0 ≤ 2-t)]

theorem short_pair : Q 0 (1/9) 1 = Q (1/8) (1/4) 1 := by
  norm_num [Q,Exterior.endpoint]

theorem one_fails {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1/4 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1/4 ∧
      a ≠ c ∧ Q a b t = Q c d t := by
  rcases h.2.eq_or_lt with e|e
  · rw [e]
    exact ⟨0,1/9,1/8,1/4,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,le_rfl,
      by norm_num,short_pair⟩
  obtain ⟨x,y,a,b,c,_,f⟩ := finite_blind {t} (by simpa using (show t ∈ Ico 0 1 from ⟨h.1,e⟩))
  exact ⟨0,x,x,y,le_rfl,a,b.le.trans c,a.le,b,c,a.ne,f t (by simp)⟩

#print axioms finite_blind
#print axioms one_fails
end
end Passive.Long
