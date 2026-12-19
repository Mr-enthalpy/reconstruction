import Passive.LandenClosed

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
namespace Warp
variable {x y e : ℝ}

abbrev Small (e : ℝ) := |e| ≤ 1/64
abbrev Input (x : ℝ) := x ∈ Icc (1:ℝ) 2

def plus (x y : ℝ) := x^2+x*y+y^2-1
def minus (x y : ℝ) := x^2-x*y+y^2-1
def cubic (e x : ℝ) := x*(1+e*(x^2-1))
def decode (x : ℝ) := (x-1)/(x+1)
def move (e x : ℝ) := decode (cubic e (cayley x))

theorem factor_bound (a : Input x) (b : Input y) :
    |plus x y| ≤ 12 ∧ |minus x y| ≤ 12 := by
  have m : x*y ≤ 4 := by nlinarith [a.1,a.2,b.1,b.2]
  have u : 0 ≤ x*y := mul_nonneg (by linarith [a.1]) (by linarith [b.1])
  unfold plus minus
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [a.1,a.2,b.1,b.2]

theorem good (p : Small e) {t : ℝ} (h : |t| ≤ 12) : 1/2 ≤ 1+e*t := by
  have m := mul_le_mul p h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m
  linarith [(abs_le.mp m).1]

theorem diff (e x y : ℝ) :
    cubic e x-cubic e y = (x-y)*(1+e*plus x y) ∧
    cubic e x+cubic e y = (x+y)*(1+e*minus x y) := by
  unfold cubic plus minus; constructor <;> ring

theorem strict (p : Small e) : StrictMonoOn (cubic e) (Icc (1:ℝ) 2) := by
  intro x a y b h
  apply sub_pos.mp
  rw [(diff e y x).1]
  exact mul_pos (sub_pos.mpr h) (by linarith [good p (factor_bound b a).1])

theorem range (p : Small e) (a : Input x) : cubic e x ∈ Icc (1:ℝ) 3 := by
  have j := (strict p).monotoneOn
  have h := j (left_mem_Icc.mpr (by norm_num)) a a.1
  have k := j a (right_mem_Icc.mpr (by norm_num)) a.2
  simp only [cubic] at h k ⊢
  constructor <;> linarith [(abs_le.mp p).2]

theorem back (a : x ∈ Icc (1:ℝ) 3) : Box (decode x) ∧ cayley (decode x) = x := by
  have p : 0 < x+1 := by linarith [a.1]
  have q : Box (decode x) := by
    rw [Box,mem_Icc,decode,div_le_iff₀ p]
    exact ⟨div_nonneg (by linarith [a.1]) p.le,by linarith [a.2]⟩
  refine ⟨q,?_⟩
  rw [cayley,div_eq_iff (by linarith [q.2] : 1-decode x ≠ 0),decode]
  field_simp
  ring

theorem spec (p : Small e) (a : 0 ≤ x) (b : x ≤ 1/3) :
    Box (move e x) ∧ cayley (move e x) = cubic e (cayley x) := by
  apply back
  apply range p
  exact ⟨cayley_one ⟨a,by linarith⟩,by
    rw [cayley,div_le_iff₀ (by linarith : 0 < 1-x)]; linarith⟩

#print axioms spec
end Warp
end
end Passive.Ellipse.Rim
