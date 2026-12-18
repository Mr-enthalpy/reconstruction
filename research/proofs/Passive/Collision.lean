import Passive.RightInverse

/-! From a missing entry to a positive exact collision with a prescribed
off-support atom. There is no input right inverse or rank assumption. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Filter Finset
open scoped Topology
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I]
  {i r : ι → ℕ} {v y w : I → ℝ} {l : List ℝ}

omit [Fintype ι] in
theorem correct_lag {n : ℕ} (t : ℝ) (d : Fin n ⊕ I → ℝ)
    (a : ι) (b : r a < n) :
    (∑ j, t*d j*design i r v y n a j) = t*d (.inl ⟨r a,b⟩) +
      ∑ j, t*d (.inr j)*atom (v j) (y j) (i a) (i a+r a) := by
  simp only [Fintype.sum_sum_type,design,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  rw [sum_eq_single (⟨r a,b⟩ : Fin n)]
  · simp
  · intro j _ ne
    have e : r a ≠ j.val := fun h => ne (Fin.ext h.symm)
    simp [e]
  · simp

theorem erased_collision (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : 4*l.length+7 ≤ Fintype.card κ)
    (sites : ∀ u ∈ l, ∀ j, ∃ t, v t = u ∧ y t = z j)
    (sep : distinct i r) (cut : missing i r l.length)
    (pos : ∀ j, 0 < w j) (unit : ∑ j, w j = 1)
    {upper : ℝ} (interior : ∀ j, 0 < v j ∧ v j < upper)
    (u q : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      ∃ (T : ℕ → ℝ) (a b c : I → ℝ),
        (∀ j, |T j| < t) ∧
        (∀ j, 0 < a j ∧ 0 < b j ∧ 0 < c j ∧ 0 < v j-t ∧ v j+t < upper) ∧
        (1/2 ≤ t^2 + ∑ j, (a j+b j+c j)) ∧ (t^2 + ∑ j, (a j+b j+c j) ≤ 2) ∧
        ∀ h, T (r h) + t^2*atom u q (i h) (i h+r h) +
          (∑ j, (a j*atom (v j+t) (y j) (i h) (i h+r h) +
            b j*atom (v j-t) (y j) (i h) (i h+r h) +
            c j*atom (v j) (y j) (i h) (i h+r h))) =
            ∑ j, w j*atom (v j) (y j) (i h) (i h+r h) := by
  classical
  obtain ⟨B,right⟩ := onto b nd s k p z inj cnt sites sep cut
  let n := 2*l.length+4
  have f := atom_split (design i r v y n) v y w pos i (fun a => i a+r a) B right u q
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, t < w j/4 ∧ t < v j ∧ t < upper-v j := by
    apply eventually_all.mpr
    intro j
    exact (gt_mem_nhds (by linarith [pos j] : (0:ℝ) < w j/4)).and
      ((gt_mem_nhds (interior j).1).and (gt_mem_nhds (sub_pos.mpr (interior j).2)))
  filter_upwards [f,small,gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with t ft sm st
  intro ht
  obtain ⟨d,a,g,m,ag,eq⟩ := ft
  let lag := fun j => if b : j < n then t*d (.inl ⟨j,b⟩) else 0
  let c := fun j => w j/2 + t*d (.inr j)
  have err (j) : |t*d j| < t := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_lt_of_lt_one_right ht (m j)
  have near (j) : w j/4 < c j ∧ c j < 3*w j/4 := by
    dsimp [c]
    constructor <;> linarith [abs_lt.mp (err (.inr j)),(sm j).1]
  refine ⟨lag,a,g,c,?_,?_,?_,?_,?_⟩
  · intro j
    unfold lag
    split
    · exact err _
    · rwa [abs_zero]
  · intro j
    exact ⟨(ag j).1,(ag j).2.1,by linarith [(near j).1,pos j],
      sub_pos.mpr (sm j).2.1,by linarith [(sm j).2.2]⟩
  · have lo : ∑ j, w j/2 ≤ ∑ j, (a j+g j+c j) := by
      apply sum_le_sum
      intro j _
      linarith [(ag j).2.2,(near j).1,pos j]
    simp only [div_eq_mul_inv,← sum_mul,unit] at lo
    linarith [sq_nonneg t]
  · have hi : ∑ j, (a j+g j+c j) ≤ ∑ j, 5*w j/4 := by
      apply sum_le_sum
      intro j _
      linarith [(ag j).2.2,(near j).2]
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,unit] at hi
    nlinarith
  intro h
  have r0 : r h < n := by have := b h; unfold n; omega
  have e := eq h
  rw [correct_lag t d h r0] at e
  have q0 :
      (∑ j, c j*atom (v j) (y j) (i h) (i h+r h)) =
        (∑ j, w j/2*atom (v j) (y j) (i h) (i h+r h)) +
        (∑ j, t*d (.inr j)*atom (v j) (y j) (i h) (i h+r h)) := by
    simp only [c,add_mul,sum_add_distrib]
  have q1 :
      (∑ j, w j*atom (v j) (y j) (i h) (i h+r h)) =
        2*(∑ j, w j/2*atom (v j) (y j) (i h) (i h+r h)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [sum_add_distrib,q0,q1,show lag (r h) = _ from dif_pos r0]
  simp only [sub_eq_add_neg]
  linarith only [e]

#print axioms erased_collision
end
end Passive.MomentSplit.Jet
