import Passive.NearZero

/-! Critical-window support tests using only a subset of the upper triangle. -/
namespace Passive.MomentSplit
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ} {M N : Table}
  {l : List ℝ} {k : ℕ}

def adjust (l : List ℝ) := slope l / roots l 1
def sparse (l : List ℝ) (M : Table) :=
  roots l 0 * anchor M + tilt l 0 M - adjust l * tilt (0::l) 0 M

structure SameMask (k : ℕ) (M N : Table) : Prop where
  diag : ∀ i, i ≤ 2*k+2 → M i i = N i i
  two : ∀ i, i ≤ 2*k+1 → M i (i+2) = N i (i+2)
  four : ∀ i, i ≤ k → M i (i+4) = N i (i+4)

theorem SameMask.j0 (h : SameMask k M N) {i : ℕ} (b : i ≤ 2*k) :
    jump M i 0 = jump N i 0 := by
  simp only [jump,diff,Nat.add_zero]
  rw [h.diag _ (by omega),h.two _ (by omega),h.diag _ (by omega),h.two _ (by omega)]

theorem SameMask.b (h : SameMask k M N) {i : ℕ} (a : i < k) :
    band M i = band N i := by
  rw [band,band,h.j0 (by omega),h.j0 (by omega)]
  have j : jump M i 2 = jump N i 2 := by
    simp only [jump,diff,show ∀ i : ℕ, i+2+2 = i+4 from fun _ => rfl]
    rw [h.two _ (by omega),h.four _ (by omega),h.two _ (by omega),h.four _ (by omega)]
  rw [j]

theorem SameMask.q (h : SameMask k M N) (p : List ℝ) {i : ℕ} (a : i+p.length ≤ 2*k) :
    test p i M = test p i N := by
  induction p generalizing i with
  | nil => exact h.j0 (by simpa using a)
  | cons y p ih =>
    simp only [List.length_cons] at a
    rw [test,test,ih (i := i+1) (by omega),ih (i := i) (by omega)]

theorem SameMask.t (h : SameMask k M N) (p : List ℝ) {i : ℕ} (a : i+p.length ≤ k+1) :
    tilt p i M = tilt p i N := by
  induction p generalizing i with
  | nil => rfl
  | cons y p ih =>
    simp only [List.length_cons] at a
    rw [tilt,tilt,ih (i := i+1) (by omega),ih (i := i) (by omega)]
    cases p with
    | nil => simp [slope,roots]
    | cons v p =>
      simp only [List.length_cons] at a
      rw [h.b (by omega)]

theorem SameMask.read (h : SameMask l.length M N) :
    sparse l M = sparse l N ∧ test (l++l) 0 M = test (l++l) 0 N := by
  refine ⟨?_,h.q _ (by simp;omega)⟩
  rw [sparse,sparse,anchor,anchor,h.diag 0 (by omega),h.diag 1 (by omega),
    h.t l (by simp),h.t (0::l) (by simp)]

theorem Ensemble.sparse_eq (h : Ensemble n M w z x) (s : safe l) (b : l.length+5 ≤ n) :
    sparse l M = ∑ i, w i*((1-(z i)^2)*((1-adjust l*x i)*roots l (x i))) := by
  have r : adjust l * roots l 1 = slope l := div_mul_cancel₀ _ s.ends.1.ne'
  rw [sparse,h.a (by omega),h.tilt_eq l (by omega),h.tilt_eq (0::l) (by simp;omega),
    mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pow_zero,one_mul,remnant,show slope (0::l) = roots l 1 by simp [slope,roots],
    roots,← r]
  ring

theorem Ensemble.sparse_exact (h : Ensemble n M w z x) (s : safe l) (a : 1 ≤ l.length)
    (b : 2*l.length+4 ≤ n) :
    (sparse l M = 0 ∧ test (l++l) 0 M = 0) ↔ supported w x l := by
  rw [h.sparse_eq s (by omega),h.test_sq _ b]
  constructor
  · rintro ⟨u,v⟩
    have dich (i : ι) : w i = 0 ∨ x i = 0 ∨ roots l (x i) = 0 := by
      have t := single_le_sum (f := fun j => w j * phi (x j)*roots l (x j)^2)
        (fun j _ => mul_nonneg (mul_nonneg (h.weight j) (phi_bound (h.power j)).1)
          (sq_nonneg _)) (mem_univ i)
      rw [v] at t
      by_cases f : w i = 0
      · exact Or.inl f
      by_cases g : x i = 0
      · exact Or.inr (Or.inl g)
      refine Or.inr (Or.inr ?_)
      by_contra q
      have m : 0 < phi (x i) := mul_pos (lt_of_le_of_ne (h.power i).1 (Ne.symm g))
        (by linarith [(h.power i).2])
      exact (mul_pos (mul_pos (lt_of_le_of_ne (h.weight i) (Ne.symm f)) m)
        (sq_pos_of_ne_zero q)).not_ge t
    have loss0 : ∑ i, w i*((1-(z i)^2)*roots l (x i)^2) = 0 := by
      have uu := congrArg (fun t => roots l 0 * t) u
      dsimp only at uu
      rw [mul_zero,mul_sum] at uu
      refine Eq.trans ?_ uu
      apply sum_congr rfl
      intro i _
      rcases dich i with f|f|f
      · simp [f]
      · rw [f]; ring
      · simp [f]
    intro i hi
    have t := single_le_sum (f := fun j => w j*((1-(z j)^2)*roots l (x j)^2))
      (fun j _ => mul_nonneg (h.weight j) (mul_nonneg
        (by linarith [(gap (h.support j)).1]) (sq_nonneg _))) (mem_univ i)
    rw [loss0] at t
    apply (roots_zero _ _).mp
    by_contra f
    exact (mul_pos hi (mul_pos (by linarith [(gap (h.support i)).1])
      (sq_pos_of_ne_zero f))).not_ge t
  · intro d
    constructor <;> apply sum_eq_zero <;> intro i _ <;>
      rcases (h.weight i).eq_or_lt with f|f
    all_goals first | simp [← f] | simp [(roots_zero _ _).mpr (d i f)]

theorem mask_identifies {κ : Type} [Fintype κ] {p y u : κ → ℝ}
    (h : Ensemble n M w z x) (g : Ensemble n N p y u) (s : safe l)
    (a : 1 ≤ l.length) (b : 2*l.length+4 ≤ n) (c : SameMask l.length M N) :
    supported w x l ↔ supported p u l := by
  rw [← h.sparse_exact s a b,← g.sparse_exact s a b,c.read.1,c.read.2]

#print axioms SameMask.read
#print axioms Ensemble.sparse_exact
#print axioms mask_identifies
end
end Passive.MomentSplit
