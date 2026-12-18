import Passive.Coordinates
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

namespace Passive.Coherent
noncomputable section
open Finset

def value {I : Type} (a b : I → ℝ) (i : I) (A Q : ℝ) := a i*A+b i*Q
def det {I : Type} (a b : I → ℝ) (i j : I) := a i*b j-b i*a j

theorem select_pair {I : Type} [Fintype I] [Nonempty I] (a b : I → ℝ) :
    ∃ i j, ∀ k A Q, |value a b k A Q| ≤ |value a b i A Q| + |value a b j A Q| := by
  classical
  obtain ⟨⟨i,j⟩,_,h⟩ := exists_max_image univ
    (fun ij : I × I => |det a b ij.1 ij.2|) univ_nonempty
  have mx (p q : I) : |det a b p q| ≤ |det a b i j| := h (p,q) (mem_univ _)
  by_cases e : det a b i j = 0
  · have zero (p q : I) : det a b p q = 0 := by
      have z := mx p q
      rw [e,abs_zero] at z
      exact abs_nonpos_iff.mp z
    obtain ⟨p,_,hp⟩ := exists_max_image univ (fun i => |a i|) univ_nonempty
    by_cases f : a p = 0
    · obtain ⟨q,_,hq⟩ := exists_max_image univ (fun i => |b i|) univ_nonempty
      have az (k : I) : a k = 0 := by
        have z := hp k (mem_univ _)
        rw [f,abs_zero] at z
        exact abs_nonpos_iff.mp z
      refine ⟨q,q,fun k A Q => ?_⟩
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      simp only [value,az,zero_mul,zero_add,abs_mul]
      exact mul_le_mul_of_nonneg_right (hq k (mem_univ _)) (abs_nonneg Q)
    refine ⟨p,p,fun k A Q => ?_⟩
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    apply le_of_mul_le_mul_left _ (abs_pos.mpr f)
    have id : a p * value a b k A Q = a k * value a b p A Q := by
      have d := zero p k
      unfold det at d
      unfold value
      linarith [congrArg (fun z => z*Q) d]
    rw [← abs_mul,id,abs_mul]
    exact mul_le_mul_of_nonneg_right (hp k (mem_univ _)) (abs_nonneg _)
  refine ⟨i,j,fun k A Q => ?_⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr e)
  have id : det a b i j * value a b k A Q =
      det a b k j * value a b i A Q + det a b i k * value a b j A Q := by
    unfold det value; ring
  rw [← abs_mul,id,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mx k j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mx i k) (abs_nonneg _))

/-- Three legal probes. The third adds one quarter of the second basis vector. -/
def probe (s t l K r : ℝ) (x y : ℕ → ℝ) (d : ℕ) (i : Fin 3) (A Q : ℝ) :=
  let B := l*A-K*Q
  let H := r*Q
  if i = 0 then 5/4*first s B H x d
  else if i = 1 then 5/4*first t B H x d
  else 5/4*first s B H x d + 1/4*second s A B H y d

theorem two_probes {s t : ℝ} (hs : 0 ≤ s) (h : s < t) (ht : t ≤ 1/4)
    (l K r : ℝ) {x y : ℕ → ℝ} (hx : Box x) (h0 : x 0 = -2) (hy : Box y) (d : ℕ) :
    let F := probe s t l K r x y d
    ∃ i j, ∀ A Q, (t-s)*size A (l*A-K*Q) (r*Q) ≤
      48*(|F i A Q| + |F j A Q|) := by
  let F := probe s t l K r x y d
  let a := fun i => F i 1 0
  let b := fun i => F i 0 1
  have eq (i : Fin 3) (A Q : ℝ) : value a b i A Q = F i A Q := by
    simp only [value,a,b,F,probe,first,second]
    split_ifs <;> ring
  obtain ⟨i,j,w⟩ := select_pair a b
  refine ⟨i,j,fun A Q => ?_⟩
  let R := |F i A Q| + |F j A Q|
  have u (k : Fin 3) : |F k A Q| ≤ R := by
    simpa only [eq] using w k A Q
  have rp : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let B := l*A-K*Q
  let H := r*Q
  have p : |5/4*first s B H x d| ≤ R := u 0
  have q : |5/4*first t B H x d| ≤ R := u 1
  have v : |5/4*first s B H x d + 1/4*second s A B H y d| ≤ R := u 2
  obtain ⟨p1,p2⟩ := abs_le.mp p
  obtain ⟨q1,q2⟩ := abs_le.mp q
  obtain ⟨v1,v2⟩ := abs_le.mp v
  have z := separate (A := A) (B := B) (H := H) (R := 8*R) hs h ht hx h0 hy d
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  change (t-s)*size A B H ≤ 48*R
  linarith

#print axioms select_pair
#print axioms two_probes
end
end Passive.Coherent
