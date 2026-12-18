import Passive.LagProbe

namespace Passive.MomentSplit.Jet
noncomputable section
open Finset
variable {ι I : Type} [Fintype ι] [Fintype I] {n d h : ℕ} {M N : Table}
  {w y v : I → ℝ} {l : List ℝ} {i r : ι → ℕ}

theorem coefficients (nd : l.Nodup) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (m : ι → ℕ) (inj : Function.Injective m) (cnt : Fintype.card ι = l.length+1) :
    ∃ b : ι → ℝ, (∑ a, b a) = 0 ∧ ∀ u ∈ l, residual m b u = 0 := by
  have one : (1:ℝ) ∉ l := by intro q; linarith [(p 1 q).2]
  have pos (v : ℝ) (hv : v ∈ (1:ℝ)::l) : 0 < v := by
    rcases List.mem_cons.mp hv with rfl|t
    · norm_num
    · exact (p v t).1
  obtain ⟨b,q⟩ := interpolate (l := 1::l) (fun a => m a+1) (fun _ _ h => inj (Nat.succ.inj h))
    cnt (List.nodup_cons.mpr ⟨one,nd⟩) pos (fun x => if x = 1 then 0 else 1)
  refine ⟨b,by simpa using q 1 (by simp),?_⟩
  intro u hu
  have ne : u ≠ 1 := by rintro rfl;contradiction
  rw [residual,q u (by simp [hu]),if_neg ne,sub_self]

theorem probe_exact (e : Ensemble n M w y v) (m : ι → ℕ) (b : ι → ℝ)
    (hh : 1 ≤ h) (hn : h < n) (bn : 2*l.length+4 ≤ n)
    (len : ∀ a, m a+(2*h+2) < n) (z : ∑ a, b a = 0)
    (q : ∀ u ∈ l, residual m b u = 0) :
    (test (l++l) 0 M = 0 ∧ probe M m b h = 0) ↔ supported w v l := by
  rw [probe_eq e m b h hn len z,e.test_sq _ bn]
  constructor
  · rintro ⟨a,t⟩
    have dich (j : I) (hj : 0 < w j) (ne : v j ∉ l) : v j = 0 := by
      by_contra u
      have f := single_le_sum (f := fun j => w j*phi (v j)*roots l (v j)^2)
        (fun j _ => mul_nonneg (mul_nonneg (e.weight j) (phi_bound (e.power j)).1)
          (sq_nonneg _)) (mem_univ j)
      rw [a] at f
      have g : 0 < phi (v j) := mul_pos (lt_of_le_of_ne (e.power j).1 (Ne.symm u))
        (by linarith [(e.power j).2])
      exact (mul_pos (mul_pos hj g) (sq_pos_of_ne_zero (mt (roots_zero _ _).mp ne))).not_ge f
    have pos (j) : 0 < contrast (v j) (y j) h :=
      lt_of_lt_of_le (by norm_num) (contrast_pos _ _ (e.power j) (e.support j) hh)
    have nn (j : I) : 0 ≤ w j * contrast (v j) (y j) h * residual m b (v j) := by
      rcases (e.weight j).eq_or_lt with f|f
      · simp [← f]
      by_cases g : v j ∈ l
      · simp [q _ g]
      have r0 : residual m b (v j) = 1 := by simp [dich j f g,residual]
      rw [r0,mul_one]
      exact (mul_pos f (pos j)).le
    intro j hj
    by_contra ne
    have u := single_le_sum (fun a _ => nn a) (mem_univ j)
    have r0 : residual m b (v j) = 1 := by simp [dich j hj ne,residual]
    rw [t,r0,mul_one] at u
    exact (mul_pos hj (pos j)).not_ge u
  · intro t
    constructor <;> apply sum_eq_zero <;> intro j _ <;>
      rcases (e.weight j).eq_or_lt with g|g
    all_goals first | simp [← g] | simp [(roots_zero _ _).mpr (t j g),q _ (t j g)]

theorem test_equal {k : ℕ}
    (diag : ∀ j ≤ 2*k+2, M j j = N j j)
    (two : ∀ j ≤ 2*k+1, M j (j+2) = N j (j+2))
    (p : List ℝ) {j : ℕ} (b : j+p.length ≤ 2*k) :
    test p j M = test p j N := by
  induction p generalizing j with
  | nil =>
    simp only [List.length_nil] at b
    simp only [test,jump,diff,Nat.add_zero]
    rw [diag _ (by omega),two _ (by omega),diag _ (by omega),two _ (by omega)]
  | cons u p ih =>
    simp only [List.length_cons] at b
    rw [test,test,ih (j := j+1) (by omega),ih (j := j) (by omega)]

theorem contains_enough (bound : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (p : ∀ u ∈ l, 0 < u ∧ u < 1/64) (sep : distinct i r)
    (first : ¬missing i r l.length) (origin : ∃ a, i a = 0 ∧ r a = 0)
    (even : d%2 = 0) (low : 4 ≤ d) (count : l.length+1 ≤ (positions r d).card) :
    Sufficient l i r := by
  classical
  have high := capacity sep bound count
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq count
  have hd : d = 2*(d/2-1)+2 := by have := even; have := low; omega
  let h := d/2-1
  have hh : 1 ≤ h := by unfold h; have := low;omega
  have hn : h ≤ 2*l.length+2 := by unfold h;have := high;omega
  let m : ↥S → ℕ := fun j => i j.val
  have lag (j : ↥S) : r j.val = d := (mem_filter.mp (sub j.property)).2
  have len (j) : m j + (2*h+2) < 2*l.length+4 := by
    change i j.val + (2*(d/2-1)+2) < _
    have := lag j
    have := bound j.val
    omega
  have inj : Function.Injective m := fun a b e =>
    Subtype.ext (sep a.val b.val e ((lag a).trans (lag b).symm))
  obtain ⟨b,z,q⟩ := coefficients nd p m inj (by rw [Fintype.card_coe,size])
  intro J K _ _ M N w y v W Y V e g same
  have diag (j : ℕ) (hj : j ≤ 2*l.length+2) : M j j = N j j := by
    obtain ⟨a,u,t⟩ : ∃ a, i a = j ∧ r a = 0 := by
      by_cases x : j = 0
      · rw [x]; exact origin
      by_contra! no
      exact first ⟨j-1,by omega,Or.inr (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)];exact no)⟩
    simpa [u,t] using same a
  have two (j : ℕ) (hj : j ≤ 2*l.length+1) : M j (j+2) = N j (j+2) := by
    obtain ⟨a,u,t⟩ : ∃ a, i a = j ∧ r a = 2 := by
      by_contra! no
      exact first ⟨j,hj,Or.inl no⟩
    simpa [u,t] using same a
  have et := test_equal diag two (l++l) (j := 0) (by simp;omega)
  have ep : probe M m b h = probe N m b h := by
    rw [probe,probe,diag 0 (by omega),diag h hn]
    congr 1
    apply sum_congr rfl
    intro j _
    have dj : M (m j) (m j+(2*h+2)) = N (m j) (m j+(2*h+2)) := by
      simpa only [lag j,← hd,show h = d/2-1 from rfl,m] using same j.val
    have := len j
    rw [difference,difference,dj,diag _ (by omega),diag _ (by omega),two _ (by omega)]
  rw [← probe_exact e.1 m b hh (by omega) le_rfl len z q,
    ← probe_exact g.1 m b hh (by omega) le_rfl len z q,et,ep]

theorem enough (bound : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (p : ∀ u ∈ l, 0 < u ∧ u < 1/64) (sep : distinct i r)
    (layout : Layout i r l.length d) : Sufficient l i r :=
  contains_enough bound nd p sep layout.first layout.origin layout.even layout.low layout.count.ge

#print axioms probe_exact
#print axioms enough
end
end Passive.MomentSplit.Jet
