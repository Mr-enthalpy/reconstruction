import Passive.Consistency

/-! Factored polynomials on the moment table. A second recursion evaluates
the polynomial after subtracting its affine interpolant at 0 and 1. -/
namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M N : Table} {e : ℝ}

def roots : List ℝ → ℝ → ℝ
  | [], _ => 1
  | v :: l, u => (u-v)*roots l u

def slope (l : List ℝ) := roots l 1 - roots l 0
def remnant (l : List ℝ) (u : ℝ) := roots l u - roots l 0 - u*slope l

def test : List ℝ → ℕ → Table → ℝ
  | [], i, m => jump m i 0
  | v :: l, i, m => test l (i+1) m - v * test l i m

def tilt : List ℝ → ℕ → Table → ℝ
  | [], _, _ => 0
  | v :: l, i, m => tilt l (i+1) m - v * tilt l i m - slope l * band m i

def cost : List ℝ → ℝ
  | [] => 4
  | v :: l => (1+|v|)*cost l + 12*|slope l|

theorem roots_append (l k : List ℝ) (u : ℝ) :
    roots (l ++ k) u = roots l u * roots k u := by
  induction l with
  | nil => simp [roots]
  | cons v l ih => simp [roots, ih, mul_assoc]

theorem roots_zero (l : List ℝ) (u : ℝ) : roots l u = 0 ↔ u ∈ l := by
  induction l with
  | nil => simp [roots]
  | cons v l ih => simp [roots, mul_eq_zero, sub_eq_zero, ih]

theorem Ensemble.test_eq (h : Ensemble n M w z x) (l : List ℝ)
    {i : ℕ} (b : i + l.length + 3 < n) :
    test l i M = ∑ j, w j * ((x j)^i * phi (x j) * roots l (x j)) := by
  induction l generalizing i with
  | nil =>
    rw [test,h.j (by simp at b; omega)]
    simp [roots,Boundary.p]
  | cons v l ih =>
    simp only [List.length_cons] at b
    rw [test,ih (i := i+1) (by omega),ih (i := i) (by omega),mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [roots,pow_succ]
    ring

theorem Ensemble.tilt_eq (h : Ensemble n M w z x) (l : List ℝ)
    {i : ℕ} (b : i + l.length + 3 < n) :
    tilt l i M = ∑ j, w j * ((x j)^i * (1-(z j)^2) * remnant l (x j)) := by
  induction l generalizing i with
  | nil => simp [tilt,remnant,slope,roots]
  | cons v l ih =>
    simp only [List.length_cons] at b
    cases l with
    | nil => simp [tilt,slope,roots,remnant]
    | cons y l =>
      simp only [List.length_cons] at b
      rw [tilt,ih (i := i+1) (by simp;omega),ih (i := i) (by simp;omega),h.b (by omega),
        mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      unfold remnant slope phi
      simp only [roots]
      ring

theorem error_step {a b c d f g r t v s : ℝ}
    (ha : |a-b| ≤ r) (hc : |c-d| ≤ r) (hf : |f-g| ≤ t) :
    |(a-v*c-s*f)-(b-v*d-s*g)| ≤ (1+|v|)*r+|s| *t := by
  rw [show (a-v*c-s*f)-(b-v*d-s*g) = ((a-b)-v*(c-d))-s*(f-g) by ring]
  refine (abs_sub ..).trans (le_trans (add_le_add (abs_sub ..) le_rfl) ?_)
  rw [abs_mul,abs_mul s]
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg v),
    mul_le_mul_of_nonneg_left hf (abs_nonneg s)]

theorem Close.factor_err (h : Close n M N e) (l : List ℝ)
    {i : ℕ} (b : i + l.length + 3 < n) :
    |test l i M-test l i N| ≤ cost l*e ∧ |tilt l i M-tilt l i N| ≤ cost l*e := by
  have he := h.nonneg (by omega)
  induction l generalizing i with
  | nil =>
    simp only [List.length_nil] at b
    rw [test,test,cost,tilt,tilt,sub_zero,abs_zero]
    exact ⟨h.q (by omega),by linarith⟩
  | cons v l ih =>
    simp only [List.length_cons] at b
    have p := ih (i := i+1) (by omega)
    have q := ih (i := i) (by omega)
    rw [cost]
    constructor
    · rw [test,test,show test l (i+1) M-v*test l i M-(test l (i+1) N-v*test l i N) =
        (test l (i+1) M-test l (i+1) N)-v*(test l i M-test l i N) by ring]
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      linarith [p.1,mul_le_mul_of_nonneg_left q.1 (abs_nonneg v),
        mul_nonneg (abs_nonneg (slope l)) he]
    · rw [tilt,tilt]
      cases l with
      | nil =>
        simp only [tilt,slope,roots]
        have : 0 ≤ |v| *e := mul_nonneg (abs_nonneg _) he
        simp only [cost,sub_self,abs_zero,mul_zero,add_zero,zero_mul]
        linarith
      | cons u l =>
        simp only [List.length_cons] at b
        refine (error_step p.2 q.2 (h.band_err (i := i) (by omega))).trans ?_
        exact le_of_eq (by ring)

#print axioms Ensemble.test_eq
#print axioms Ensemble.tilt_eq
#print axioms Close.factor_err
end
end Passive.MomentSplit
