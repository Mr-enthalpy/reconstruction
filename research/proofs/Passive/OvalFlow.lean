import Passive.OvalConvex
import Passive.OvalOrder

namespace Passive.Ellipse.Flow
noncomputable section
open Real Set Threshold Rim
abbrev Small (e : ℝ) := |e| ≤ 1/64
abbrev Site (x : ℝ) := x ∈ Icc (0:ℝ) (1/4)
abbrev Gain (l : ℝ) := l ∈ Icc (0:ℝ) 1
variable {e l x y : ℝ}

def step (e l x : ℝ) := (x+e*first l x)/(1+x*(e*first l x))

theorem speed_bound (a : Gain l) (b : Site x) : |first l x| ≤ 2*x := by
  have p : 0 < 1-x^2 := by nlinarith [b.1,b.2]
  rw [first,abs_div,abs_of_pos p,div_le_iff₀ p,abs_le]
  have k := mul_le_mul_of_nonneg_right a.2 b.1
  have m := mul_nonneg a.1 b.1
  have u := mul_le_mul_of_nonneg_left (show x^2 ≤ 1/4 by nlinarith [b.1,b.2]) b.1
  constructor <;> nlinarith [b.1]

theorem unit (a : Gain l) (b : Site x) : |first l x| ≤ 1 :=
  (speed_bound a b).trans (by linarith [b.2])

theorem bound (p : Small e) (a : Gain l) (b : Site x) : |e*first l x| ≤ x/16 := by
  rw [abs_mul]
  linarith [mul_le_mul p (speed_bound a b) (abs_nonneg _) (by norm_num),b.1]

theorem denom (p : Small e) (a : Gain l) (b : Site x) : 1/2 ≤ 1+x*(e*first l x) := by
  have h := (abs_le.mp (bound p a b)).1
  nlinarith [mul_le_mul_of_nonneg_left h b.1,b.1,b.2]

theorem box_step (p : Small e) (a : Gain l) (b : Site x) : Box (step e l x) := by
  obtain ⟨u,v⟩ := abs_le.mp (bound p a b)
  have d := denom p a b
  rw [step,Box,mem_Icc,div_le_iff₀ (by linarith : 0 < 1+x*(e*first l x))]
  exact ⟨div_nonneg (by linarith [b.1]) (by linarith),
    by nlinarith [mul_le_mul_of_nonneg_left u b.1,b.1,b.2]⟩

theorem cayley_step (p : Small e) (a : Gain l) (b : Site x) :
    cayley (step e l x) = cayley x * cayley (e*first l x) := by
  have h : 0 < 1-step e l x := by linarith [(box_step p a b).2]
  have d : 0 < 1+x*(e*first l x) := by linarith [denom p a b]
  have t : 0 < 1-e*first l x := by linarith [(abs_le.mp (bound p a b)).2,b.2]
  have r : 0 < 1-x := by linarith [b.2]
  rw [cayley,div_eq_iff h.ne',cayley,cayley,step]
  generalize e*first l x = y at t d ⊢
  have w : 0 < 1+y*x := by rwa [mul_comm y]
  field_simp [w.ne',d.ne']
  ring

theorem reflection (p : Small e) (a : Gain l) (b : Site x) :
    cayley (step e l x) * cayley (step (-e) l x) = cayley x ^ 2 := by
  have q : Small (-e) := by rwa [Small,abs_neg]
  have u : |e*first l x| < 1 := by linarith [bound p a b,b.2]
  have r : 0 < 1-e*first l x := by linarith [(abs_lt.mp u).2]
  have s : 0 < 1+e*first l x := by linarith [(abs_lt.mp u).1]
  rw [cayley_step p a b,cayley_step q a b,neg_mul,mul_mul_mul_comm,← sq,
    show cayley (e*first l x) * cayley (-(e*first l x)) = 1 by
      rw [cayley,cayley,sub_neg_eq_add,← sub_eq_add_neg]
      field_simp, mul_one]

#print axioms reflection
end
end Passive.Ellipse.Flow
