import Passive.Interpolation
import Passive.Minimum

/-! A second scalar test for arbitrary positions on an even lag. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Boundary
variable {ι I : Type} [Fintype ι] [Fintype I] {n : ℕ} {M : Table} {w y v : I → ℝ}

def contrast (x z : ℝ) (h : ℕ) := 1-atom x z h h
def difference (M : Table) (j h : ℕ) :=
  M j (j+(2*h+2)) - M (j+h+1) (j+h+1) + M (j+1) (j+1) - M j (j+2)
def probe (M : Table) (m : ι → ℕ) (b : ι → ℝ) (h : ℕ) :=
  M 0 0-M h h - ∑ a, b a * difference M (m a) h
def residual (m : ι → ℕ) (b : ι → ℝ) (x : ℝ) := 1-∑ a, b a * x^(m a+1)

theorem contrast_pos (x z : ℝ) (a : 0 ≤ x ∧ x ≤ 1/4) (s : |z| ≤ 1/2)
    {h : ℕ} (hh : 1 ≤ h) : 7/16 ≤ contrast x z h := by
  obtain ⟨r,rfl⟩ : ∃ r, h = r+1 := ⟨h-1,by omega⟩
  have k : |p x z (r+2)| ≤ 3/4 := by
    rw [p]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg a.1]
    linarith [mul_le_of_le_one_right (abs_nonneg z) (ray_bound a.1 a.2 s (r+1)),
      mul_le_of_le_one_right a.1 (ray_bound a.1 a.2 s r),a.2]
  have q := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at q
  unfold contrast atom
  nlinarith

theorem center_even (x z : ℝ) (h : ℕ) : center x z (2*h) = atom x z h h := by
  rw [center,show 2*h/2 = h by omega,show 2*h-h = h by omega]

theorem difference_atom (x z : ℝ) (j h : ℕ) :
    difference (atom x z) j h = x^(j+1)*contrast x z h := by
  have d := single x z j 0
  change diff (atom x z) j 0 = _ at d
  simp only [diff,Nat.add_zero,p,mul_one] at d
  rw [difference,entry,show 2*j+(2*h+2) = 2*(j+h+1) by omega,
    inner_center,center_even,center_even,contrast]
  linarith

theorem diff_read {T : ℕ → ℝ}
    (a : ∀ i r, i+r < n → M i (i+r) = (∑ j, w j*atom (v j) (y j) i (i+r)) + T r)
    (j h : ℕ) (len : j+(2*h+2) < n) :
    difference M j h = (∑ u, w u * ((v u)^(j+1)*contrast (v u) (y u) h)) +
      (T (2*h+2)-T 2) := by
  simp only [← difference_atom,difference,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  rw [a j (2*h+2) len,show M (j+h+1) (j+h+1) = _ from a (j+h+1) 0 (by omega),show M (j+1) (j+1) = _ from a (j+1) 0 (by omega),a j 2 (by omega)]
  ring

theorem probe_eq (e : Ensemble n M w y v) (m : ι → ℕ) (b : ι → ℝ)
    (h : ℕ) (hn : h < n) (len : ∀ a, m a+(2*h+2) < n) (z : ∑ a, b a = 0) :
    probe M m b h = ∑ j, w j * contrast (v j) (y j) h * residual m b (v j) := by
  obtain ⟨T,t⟩ := e.data
  have first : M 0 0-M h h = ∑ j, w j * contrast (v j) (y j) h := by
    rw [t 0 0 (by omega),show M h h = _ from t h 0 (by omega),add_sub_add_right_eq_sub,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [contrast,atom,p,mul_one]
    ring
  have ds (j : ι) := diff_read t (m j) h (len j)
  rw [probe,first]
  simp_rw [ds,mul_add,mul_sum]
  rw [sum_add_distrib,← sum_mul,z,zero_mul,add_zero,sum_comm (s := univ (α := ι)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [residual,mul_sub,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  ring

#print axioms probe_eq
end
end Passive.MomentSplit.Jet
