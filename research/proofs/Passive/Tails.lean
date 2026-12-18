import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two translated rational probes. The index starts at the left end of
the pole interval. A prefix with zero endpoints cancels both parities. -/
namespace Passive.Tails
noncomputable section
open Finset
variable {m : ℕ} {H A B Y G I : ℕ → ℝ} {v c e : ℝ}

def read (m : ℕ) (H F : ℕ → ℝ) := ∑ i ∈ range m, H (i+1)*F i
def step (F : ℕ → ℝ) (i : ℕ) := F i - F (i+2)
def pair (m : ℕ) (A F : ℕ → ℝ) :=
  ∑ i ∈ range m, A i * (F i + F (i+1))

theorem telescope (m : ℕ) (H F : ℕ → ℝ) :
    pair m (fun i => H (i+1) - H i) F =
      read m H (step F) + H m * (F m + F (m+1)) - H 0 * (F 0 + F 1) := by
  unfold pair read step
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

/-- G represents the simple poles and Y the double poles. The total
response of the rational probe is pair A G + pair B Y. -/
theorem translated (hz : H 0 = 0) (he : H m = 0)
    (ha : ∀ i ∈ range m, A i = H (i+1) - H i)
    (hi : ∀ i ∈ range m, I (i+1) = Y i - v*step Y i + c*step G i) :
    read m H (fun i => Y i - I (i+1)) =
      v * read m H (step Y) + c * pair m B Y - c * (pair m A G + pair m B Y) := by
  have t : pair m A G = read m H (step G) := by
    calc
      _ = pair m (fun i => H (i+1) - H i) G :=
        sum_congr rfl fun i hi => by rw [ha i hi]
      _ = _ := by rw [telescope, hz, he]; ring
  rw [t, show ∀ x y z : ℝ, x+c*y-c*(z+y) = x-c*z by intros; ring]
  unfold read
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i h
  dsimp only
  rw [hi i h]
  ring

def cost (m : ℕ) (F : ℕ → ℝ) := ∑ i ∈ range m, |F i|

theorem box {F D : ℕ → ℝ} (test : ∀ i ∈ range m, |D i| ≤ e) :
    |∑ i ∈ range m, F i * D i| ≤ cost m F * e := by
  unfold cost
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (test i h) (abs_nonneg _)

/-- Errors in the two pure orders enter as a convex combination. -/
theorem noisy {X J : ℕ → ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hx : ∀ i, |X i - Y i| ≤ e) (hj : ∀ i, |J i - I i| ≤ e)
    (hz : H 0 = 0) (he : H m = 0)
    (ha : ∀ i ∈ range m, A i = H (i+1) - H i)
    (hi : ∀ i ∈ range m, I (i+1) = Y i - v*step Y i + c*step G i) :
    |read m H (fun i => X i - J (i+1)) - v*read m H (step X) - c*pair m B X| ≤
      (2*cost m (fun i => H (i+1)) + 2*|c| * cost m B)*e +
      |c| * |pair m A G + pair m B Y| := by
  let D := fun i => (1-v)*(X i-Y i) + v*(X (i+2)-Y (i+2)) - (J (i+1)-I (i+1))
  have bd : ∀ i ∈ range m, |D i| ≤ 2*e := by
    intro i _
    unfold D
    refine (abs_sub _ _).trans ?_
    have k := abs_add_le ((1-v)*(X i-Y i)) (v*(X (i+2)-Y (i+2)))
    rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (sub_nonneg.mpr hv')] at k
    linarith [mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr hv'),
      mul_le_mul_of_nonneg_left (hx (i+2)) hv, hj (i+1)]
  have b₁ : |read m H D| ≤ cost m (fun i => H (i+1)) * (2*e) := box bd
  have b₂ : |pair m B X - pair m B Y| ≤ cost m B * (2*e) := by
    unfold pair
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    apply box
    intro i _
    rw [show X i + X (i+1) - (Y i + Y (i+1)) =
      (X i - Y i) + (X (i+1) - Y (i+1)) by ring]
    exact (abs_add_le ..).trans (by linarith [hx i, hx (i+1)])
  have eq : read m H D = (read m H (fun i => X i-J (i+1)) - v*read m H (step X)) -
      (read m H (fun i => Y i-I (i+1)) - v*read m H (step Y)) := by
    unfold read
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold D step
    ring
  rw [translated (B := B) hz he ha hi] at eq
  rw [show read m H (fun i => X i - J (i+1)) - v*read m H (step X) - c*pair m B X =
    read m H D - c*(pair m B X-pair m B Y) - c*(pair m A G + pair m B Y) by
      rw [eq]; ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (le_of_eq (abs_mul ..)))
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left b₂ (abs_nonneg c)]

/-- Opposite signs in one column prevent cancellation in both inverse rows. -/
theorem resolve {p q d f s t X Y E : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hp : s ≤ p) (hq : s ≤ q) (hd : t ≤ d) (hf : t ≤ f)
    (h : |-p*X+d*Y| ≤ E) (k : |q*X+f*Y| ≤ E) :
    s*|X| ≤ E ∧ t*|Y| ≤ E := by
  have a := abs_le.mp h
  have b := abs_le.mp k
  rcases le_total 0 X with x | x <;> rcases le_total 0 Y with y | y
  · rw [abs_of_nonneg x, abs_of_nonneg y]
    constructor <;> nlinarith [b.2]
  · rw [abs_of_nonneg x, abs_of_nonpos y]
    constructor <;> nlinarith [a.1]
  · rw [abs_of_nonpos x, abs_of_nonneg y]
    constructor <;> nlinarith [a.2]
  · rw [abs_of_nonpos x, abs_of_nonpos y]
    constructor <;> nlinarith [b.1]

/-- Constructive decoder, including invertibility of the measured system. -/
theorem decode {p q d f s t z w E : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hp : s ≤ p) (hq : s ≤ q) (hd : t ≤ d) (hf : t ≤ f)
    (h : |z - -p*v - d*c| ≤ E) (k : |w - q*v - f*c| ≤ E) :
    0 < p*f+q*d ∧ s*|(d*w-f*z)/(p*f+q*d)-v| ≤ E ∧
      t*|(p*w+q*z)/(p*f+q*d)-c| ≤ E := by
  have det := add_pos (mul_pos (hs.trans_le hp) (ht.trans_le hf))
    (mul_pos (hs.trans_le hq) (ht.trans_le hd))
  have eq : (p*f+q*d)*(p*f+q*d)⁻¹ = 1 := mul_inv_cancel₀ det.ne'
  refine ⟨det, resolve hs ht hp hq hd hf ?_ ?_⟩
  · convert h using 2
    simp only [div_eq_mul_inv]
    linear_combination z * eq
  · convert k using 2
    simp only [div_eq_mul_inv]
    linear_combination w * eq

#print axioms decode
#print axioms telescope
#print axioms translated
#print axioms noisy
#print axioms resolve
end
end Passive.Tails
