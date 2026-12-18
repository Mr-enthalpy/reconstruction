import Passive.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Robust separation of the three normal responses in theorem 17. -/
namespace Passive.Coherent
noncomputable section
open Core

def Box (x : ℕ → ℝ) := ∀ i, |x i| ≤ 2
variable {s t A B H R : ℝ} {x y : ℕ → ℝ}

theorem bounded (hs : 0 ≤ s) (hu : s ≤ 1/4) (hx : Box x) (i n : ℕ) :
    |row s x i n| ≤ 3 := by
  have r := rowBound hs (by linarith) (by norm_num : (0:ℝ) ≤ 2) x i n
    (fun j _ _ => by
      have z := abs_le.mp (hx j)
      unfold Close
      constructor <;> linarith)
  unfold Close at r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem slope (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 1/4) (hx : Box x) (i n : ℕ) :
    |row s x i n-row t x i n| ≤ 4*(t-s) := by
  induction n generalizing i with
  | zero => simp only [row,sub_self,abs_zero]; linarith
  | succ n ih =>
    have r := (abs_le.mp (bounded hs (h.trans ht) hx (i+1) n))
    have u := abs_le.mp (ih (i+1))
    have v := sub_nonneg.mpr h
    have w := hs.trans h
    simp only [row]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left r.1 v,
      mul_le_mul_of_nonneg_left r.2 v,mul_le_mul_of_nonneg_left u.1 w,
      mul_le_mul_of_nonneg_left u.2 w,mul_le_mul_of_nonneg_right ht v]

theorem determinant (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 1/4) (hx : Box x)
    (h0 : x 0 = -2) (d : ℕ) :
    7/4*(t-s) ≤ s*row t x 0 (d+1) - t*row s x 0 (d+1) := by
  have a : 0 ≤ s*t := mul_nonneg hs (hs.trans h)
  have b : s*t ≤ 1/16 := by nlinarith [mul_le_mul_of_nonneg_right h (hs.trans h)]
  have c := mul_le_mul_of_nonneg_left (abs_le.mp (slope hs h ht hx 1 d)).1 a
  simp only [row,h0]
  linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h)]

def size (A B H : ℝ) := max |A| (max |B| |H|)
def first (u B H : ℝ) (x : ℕ → ℝ) (d : ℕ) := u*B+H*row u x 0 (d+1)
def second (u A B H : ℝ) (y : ℕ → ℝ) (d : ℕ) := A-u^2*B+H*row u y 0 (d+1)

theorem separate (hs : 0 ≤ s) (h : s < t) (ht : t ≤ 1/4) (hx : Box x)
    (h0 : x 0 = -2) (hy : Box y) (d : ℕ)
    (p : |first s B H x d| ≤ R) (q : |first t B H x d| ≤ R)
    (r : |second s A B H y d| ≤ R) :
    (t-s)*size A B H ≤ 6*R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans p
  have ht0 : 0 ≤ t := hs.trans h.le
  let f := row s x 0 (d+1)
  let g := row t x 0 (d+1)
  let j := row s y 0 (d+1)
  have hf : |f| ≤ 3 := bounded hs (h.le.trans ht) hx _ _
  have hg : |g| ≤ 3 := bounded ht0 ht hx _ _
  have hj : |j| ≤ 3 := bounded hs (h.le.trans ht) hy _ _
  have det : 7/4*(t-s) ≤ s*g-t*f := determinant hs h.le ht hx h0 d
  have dp : 0 ≤ s*g-t*f := by linarith
  change |s*B+H*f| ≤ R at p
  change |t*B+H*g| ≤ R at q
  change |A-s^2*B+H*j| ≤ R at r
  have b : (t-s)* |B| ≤ 4*R := by
    have e : (s*g-t*f)* |B| ≤ 3*R+3*R := by
      rw [← abs_of_nonneg dp,← abs_mul,show (s*g-t*f)*B = g*(s*B+H*f)-f*(t*B+H*g) by ring]
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hg p (abs_nonneg _) (by norm_num))
        (mul_le_mul hf q (abs_nonneg _) (by norm_num))
    linarith [mul_le_mul_of_nonneg_right det (abs_nonneg B)]
  have a : (t-s)* |H| ≤ R/2 := by
    have e : (s*g-t*f)* |H| ≤ s*R+t*R := by
      rw [← abs_of_nonneg dp,← abs_mul,show (s*g-t*f)*H = s*(t*B+H*g)-t*(s*B+H*f) by ring]
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht0]
      exact add_le_add (mul_le_mul_of_nonneg_left q hs) (mul_le_mul_of_nonneg_left p ht0)
    linarith [mul_le_mul_of_nonneg_right det (abs_nonneg H),
      mul_le_mul_of_nonneg_right ht hR,mul_le_mul_of_nonneg_right h.le hR]
  have u : |A| ≤ R+1/16* |B|+3* |H| := by
    have e := abs_sub (A-s^2*B+H*j+s^2*B) (H*j)
    rw [show A-s^2*B+H*j+s^2*B-H*j=A by ring] at e
    apply e.trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
      exact add_le_add r (mul_le_mul_of_nonneg_right (by nlinarith : s^2 ≤ 1/16) (abs_nonneg B))
    · rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hj (abs_nonneg H)
  have w : (t-s)* |A| ≤ 6*R := by
    linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_right ht hR,mul_nonneg hs hR]
  unfold size
  rcases max_choice |A| (max |B| |H|) with m|m
  · rw [m]; exact w
  · rw [m]
    rcases max_choice |B| |H| with e|e <;> rw [e] <;> linarith

theorem robust (hs : 0 ≤ s) (h : s < t) (ht : t ≤ 1/4) (hx : Box x)
    (h0 : x 0 = -2) (hy : Box y) (d : ℕ) (f g j : ℝ)
    (p : |first s B H x d - f| ≤ (t-s)*size A B H/12)
    (q : |first t B H x d - g| ≤ (t-s)*size A B H/12)
    (r : |second s A B H y d - j| ≤ (t-s)*size A B H/12) :
    (t-s)*size A B H/12 ≤ size f g j := by
  let e := (t-s)*size A B H/12
  have aux (a b : ℝ) (ha : |a-b| ≤ e) (hb : |b| ≤ size f g j) :
      |a| ≤ size f g j + e := by
    have a1 := abs_add_le (a-b) b
    rw [sub_add_cancel] at a1
    linarith
  have w := separate hs h ht hx h0 hy d (aux _ _ p (le_max_left _ _))
    (aux _ _ q ((le_max_left _ _).trans (le_max_right _ _)))
    (aux _ _ r ((le_max_right _ _).trans (le_max_right _ _)))
  unfold e at w; linarith

/-- The only properties of the limiting interference kernel used above. -/
def kernel (m : ℕ) : ℝ :=
  if m = 0 then -2 else if m = 1 then -1/2 else 2/((m : ℝ)^2-1)

theorem kernel_box : Box kernel := by
  intro m
  unfold kernel
  split
  · norm_num
  next h0 =>
    split
    · norm_num
    next h1 =>
      have a : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have b : 0 < (m : ℝ)^2 - 1 := by nlinarith
      rw [abs_of_nonneg (div_nonneg (by norm_num) b.le),div_le_iff₀ b]
      nlinarith

theorem kernel_second : Box (fun i => kernel (if i = 0 then 1 else i-1)) :=
  fun _ => kernel_box _

#print axioms robust
#print axioms kernel_box
#print axioms determinant
#print axioms separate
end
end Passive.Coherent
