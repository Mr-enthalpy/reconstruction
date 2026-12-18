import Passive.NodeOptimal
import Passive.NodeScale

namespace Passive.Nodes
noncomputable section
open Real Leak Exterior Cosine
variable {a b : ℝ} {k : ℕ}

def angles (a b : ℝ) (k : ℕ) (x : ℝ) := Exterior.arg a b (x * π / k)
def extrema (a b : ℝ) (k : ℕ) (i : Fin (k+1)) := angles a b k i.val
def cheb (a b : ℝ) (k : ℕ) (i : Fin k) := -angles a b k ((i.val:ℝ)+1/2)
def discard (a b : ℝ) (k : ℕ) := vec (k+1) (wall a b k)

theorem angular (ab : a < b) (hk : 0 < k) :
    StrictAntiOn (angles a b k) (Set.Icc 0 k) := by
  have h {x : ℝ} (hx : x ∈ Set.Icc 0 (k:ℝ)) : x * π / k ∈ Set.Icc 0 π :=
    ⟨div_nonneg (mul_nonneg hx.1 pi_pos.le) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [hx.2,pi_pos])⟩
  intro x hx y hy xy
  have g := strictAntiOn_cos (h hx) (h hy)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right xy pi_pos) (by positivity))
  exact add_lt_add_left (mul_lt_mul_of_pos_left g (by linarith : 0 < (b-a)/2)) _

theorem angular_mem (ab : a < b) (k : ℕ) (x : ℝ) : -angles a b k x ∈ Set.Icc a b := by
  unfold angles Exterior.arg
  constructor <;> nlinarith [neg_one_le_cos (x*π/k),cos_le_one (x*π/k)]

theorem extrema_anti (ab : a < b) (hk : 0 < k) : StrictAnti (extrema a b k) := by
  have mem (i : Fin (k+1)) : (i.val:ℝ) ∈ Set.Icc 0 (k:ℝ) :=
    ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  exact fun i j lt => angular ab hk (mem i) (mem j) (by exact_mod_cast lt)

theorem alternates (ab : a < b) (hk : 0 < k) (i : Fin (k+1)) :
    (wall a b k).eval (extrema a b k i) = (-1:ℝ)^i.val := by
  rw [extrema,angles,on_wall ab,wave,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  simpa using cos_nat_mul_pi_sub 0 i.val

theorem cheb_order (ab : a < b) (hk : 0 < k) : StrictMono (cheb a b k) := by
  have mem (i : Fin k) : (i.val:ℝ)+1/2 ∈ Set.Icc 0 (k:ℝ) := by
    have h : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    exact ⟨by positivity,by linarith⟩
  intro i j lt
  exact neg_lt_neg (angular ab hk (mem i) (mem j)
    (add_lt_add_right (by exact_mod_cast lt : (i.val:ℝ) < j.val) _))

theorem cheb_zero (ab : a < b) (hk : 0 < k) (i : Fin k) :
    (wall a b k).eval (-cheb a b k i) = 0 := by
  rw [cheb,neg_neg,angles,on_wall ab,wave,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    show ((i.val:ℝ)+1/2)*π = i.val*π + π/2 by ring,cos_add_pi_div_two,sin_nat_mul_pi,neg_zero]

theorem wall_degree (a b : ℝ) (k : ℕ) : (wall a b k).natDegree < k+1 :=
  Nat.lt_succ_of_le (deg _ _ _)

theorem edge_exact (lo : 0 ≤ a) (ab : a < b) (hk : 0 < k) :
    (∀ i, cheb a b k i ∈ Set.Icc a b) ∧ 0 < len (discard a b k) ∧
    best (Set.Icc a b) k (k+1) = 1 / len (discard a b k) ∧
    fixed (Set.Icc a b) (k+1) (cheb a b k) = best (Set.Icc a b) k (k+1) := by
  have h (i) : -extrema a b k i ∈ Set.Icc a b := angular_mem ab _ _
  exact ⟨fun _ => angular_mem ab _ _,exact_width (extrema_anti ab hk)
    (fun i => neg_nonneg.mp (lo.trans (h i).1)) h (wall_degree a b k)
    (alternates ab hk) (cheb_order ab hk).injective (cheb_zero ab hk)
    (fun _ ht => wall_small ab k ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩)⟩

#print axioms alternates
#print axioms cheb_order
#print axioms cheb_zero
#print axioms edge_exact
end
end Passive.Nodes
