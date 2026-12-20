import Passive.RayAmplify

namespace Passive.Ray.Step
noncomputable section
open Real Period Finset
variable {r s t x : ℝ}

theorem mid (h : Step r s) : s ∈ Set.Ioo 0 r := by
  obtain ⟨p,q,a,b,e⟩ := h
  exact ⟨a,by nlinarith [mul_pos p (show 0 < 1-s^2 by nlinarith)]⟩

theorem ends (h : Step r s) (u : t ∈ Set.Ioo 0 (s^2)) :
    undo s (√t) ∈ Set.Ioo 0 r ∧ undo s (-√t) ∈ Set.Ioo 0 r ∧
    recenter s (undo s (√t)) = √t ∧ recenter s (undo s (-√t)) = -√t := by
  have a := h.a
  have p := sqrt_pos.mpr u.1
  have b := (sqrt_lt u.1.le a.le).mpr u.2
  have aux {z : ℝ} (l : -s < z) (j : z < s) :
      undo s z ∈ Set.Ioo 0 r ∧ recenter s (undo s z) = z := by
    have v := h.reverse (t := z) ⟨l.le,j.le⟩
    have k : recenter s r = s := by
      rw [recenter,div_eq_iff (denom_pos h.q ⟨h.p.le,le_rfl⟩ (Set.Ioo_subset_Icc_self h.mid)).ne']
      linarith [h.eq]
    refine ⟨⟨v.1.1.lt_of_ne ?_,v.1.2.lt_of_ne ?_⟩,v.2⟩
    · intro e
      rw [← e] at v
      simp [recenter] at v
      linarith
    · intro e
      rw [e,k] at v
      linarith
  obtain ⟨c,d⟩ := aux (by linarith : -s < √t) b
  obtain ⟨e,f⟩ := aux (by linarith : -s < -√t) (by linarith)
  exact ⟨c,e,d,f⟩

theorem split (h : Step r s) (S : Finset ℝ) (u : ∀ t ∈ S, t ∈ Set.Ioo 0 (s^2)) :
    ∃ T : Finset ℝ, T.card = S.card+S.card ∧ s ∉ T ∧ (∀ t ∈ T, t ∈ Set.Ioo 0 r) ∧
      ∀ x ∈ Set.Icc 0 r, ∏ y ∈ T, rho x y = ∏ t ∈ S, rho ((recenter s x)^2) t := by
  let f (t : ℝ) := undo s (√t)
  let g (t : ℝ) := undo s (-√t)
  have a (t : ℝ) (e : t ∈ S) : recenter s (f t) = √t := (h.ends (u t e)).2.2.1
  have b (t : ℝ) (e : t ∈ S) : recenter s (g t) = -√t := (h.ends (u t e)).2.2.2
  have fi : Set.InjOn f ↑S := by
    intro i hi j hj eq
    have v := congrArg (fun z => (recenter s z)^2) eq
    dsimp only at v
    rwa [a _ hi,a _ hj,sq_sqrt (u i hi).1.le,sq_sqrt (u j hj).1.le] at v
  have gi : Set.InjOn g ↑S := by
    intro i hi j hj eq
    have v := congrArg (fun z => (recenter s z)^2) eq
    dsimp only at v
    rwa [b _ hi,b _ hj,neg_sq,neg_sq,sq_sqrt (u i hi).1.le,sq_sqrt (u j hj).1.le] at v
  have l (z : ℝ) (e : z ∈ S.image f) : 0 < recenter s z ∧ z ∈ Set.Ioo 0 r := by
    obtain ⟨t,j,rfl⟩ := mem_image.mp e
    rw [a t j]
    exact ⟨sqrt_pos.mpr (u t j).1,(h.ends (u t j)).1⟩
  have m (z : ℝ) (e : z ∈ S.image g) : recenter s z < 0 ∧ z ∈ Set.Ioo 0 r := by
    obtain ⟨t,j,rfl⟩ := mem_image.mp e
    rw [b t j]
    exact ⟨neg_neg_of_pos (sqrt_pos.mpr (u t j).1),(h.ends (u t j)).2.1⟩
  have d := disjoint_left.mpr (fun {z} e j => (l z e).1.not_ge (m z j).1.le)
  refine ⟨S.image f ∪ S.image g,by rw [card_union_of_disjoint d,card_image_of_injOn fi,
    card_image_of_injOn gi],?_,?_,?_⟩
  · intro e
    have k : recenter s s = 0 := by simp [recenter]
    rcases mem_union.mp e with j|j
    · linarith [(l s j).1]
    · linarith [(m s j).1]
  · intro z e
    exact (mem_union.mp e).elim (fun j => (l z j).2) (fun j => (m z j).2)
  · intro x hx
    rw [prod_union d,prod_image fi,prod_image gi,← prod_mul_distrib]
    refine prod_congr rfl fun t ht => ?_
    rw [rho_symm x,rho_symm x,rho_symm _ t]
    exact (h.roots (Set.Ioo_subset_Icc_self (u t ht))).2.2 _ hx

#print axioms split
end
end Passive.Ray.Step
