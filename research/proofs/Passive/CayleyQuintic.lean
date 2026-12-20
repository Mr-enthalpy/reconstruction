import Passive.CayleyCost

namespace Passive.Ellipse.Rim.Warp
noncomputable section
open Real Set
variable {a b e x y : ℝ}

def quintic (a b e x : ℝ) := x*(1+e*((x^2-a^2)*(x^2-b^2)/8))
def evenPart (a b x y : ℝ) := (x^2+y^2-a^2)*(x^2+y^2-b^2) - (x*y)^2
def oddPart (a b x y : ℝ) := x*y*(x^2+y^2-a^2-b^2)
def alpha (a b x y : ℝ) := (evenPart a b x y+oddPart a b x y)/8
def beta (a b x y : ℝ) := (evenPart a b x y-oddPart a b x y)/8

theorem powers (h : Input x) : 1 ≤ x^2 ∧ x^2 ≤ 4 := by
  constructor <;> nlinarith [h.1,h.2]

theorem parts (l : Input a) (u : Input b) (p : Input x) (q : Input y) :
    |alpha a b x y| ≤ 12 ∧ |beta a b x y| ≤ 12 := by
  obtain ⟨l₁,l₂⟩ := powers l
  obtain ⟨u₁,u₂⟩ := powers u
  obtain ⟨p₁,p₂⟩ := powers p
  obtain ⟨q₁,q₂⟩ := powers q
  have s : |x^2+y^2-a^2| ≤ 7 := abs_le.mpr ⟨by linarith,by linarith⟩
  have t : |x^2+y^2-b^2| ≤ 7 := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |x^2+y^2-a^2-b^2| ≤ 6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have r : |x*y| ≤ 4 := by
    have a : 0 ≤ x := by linarith [p.1]
    have b : 0 ≤ y := by linarith [q.1]
    rw [abs_of_nonneg (mul_nonneg a b)]
    linarith [mul_le_mul p.2 q.2 b (by norm_num)]
  have m := mul_le_mul s t (abs_nonneg _) (by norm_num)
  have n := mul_le_mul r v (abs_nonneg _) (by norm_num)
  have k := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [← abs_mul,abs_le] at m n
  rw [sq_abs] at k
  unfold alpha beta evenPart oddPart
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [m,n,k,sq_nonneg (x*y)]

theorem quintic_pair (a b e x y : ℝ) :
    quintic a b e x - quintic a b e y = (x-y)*(1+e*alpha a b x y) ∧
    quintic a b e x + quintic a b e y = (x+y)*(1+e*beta a b x y) := by
  unfold quintic alpha beta evenPart oddPart
  constructor <;> ring

theorem quintic_mono (l : Input a) (u : Input b) (h : Small e) :
    StrictMonoOn (quintic a b e) (Icc (1:ℝ) 2) := by
  intro x p y q r
  apply sub_pos.mp
  rw [(quintic_pair ..).1]
  exact mul_pos (sub_pos.mpr r) (by linarith [good h (parts l u q p).1])

theorem quintic_range (l : Input a) (u : Input b) (h : Small e)
    (p : a ≤ x) (q : x ≤ b) : a ≤ quintic a b e x ∧ quintic a b e x ≤ b := by
  have r : Input x := ⟨l.1.trans p,q.trans u.2⟩
  have j := (quintic_mono l u h).monotoneOn
  have m := j l r p
  have n := j r u q
  simpa [quintic] using And.intro m n

theorem quintic_cost (l : Input a) (u : Input b) (h : Small e) (p : Input x) (q : Input y) (n : ℕ) :
    costD n (|quintic a b e x-quintic a b e y| /(quintic a b e x+quintic a b e y)) ≤
    costD (n+1) (|x-y| /(x+y)) + (-e/4)*oddPart a b x y + 288*e^2 := by
  obtain ⟨v,w⟩ := parts l u p q
  have i : 0 < 1+e*alpha a b x y := by linarith [good h v]
  rw [(quintic_pair ..).1,(quintic_pair ..).2,abs_mul,abs_of_pos i,mul_div_mul_comm]
  rw [show -e/4*oddPart a b x y=e*(beta a b x y-alpha a b x y) by unfold alpha beta; ring]
  exact scaled_cost h v w _ _

#print axioms quintic_range
#print axioms quintic_cost
end
end Passive.Ellipse.Rim.Warp
