import Passive.Constrained

namespace Passive.Charge
noncomputable section
open MeasureTheory Filter Topology

theorem mix_mono {t u v w U V W : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (a : u ≤ U) (b : v ≤ V) (c : w ≤ W) :
    mix t u v w ≤ mix t U V W :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (sq_nonneg _))
    (mul_le_mul_of_nonneg_left b
      (mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr hu))))
    (mul_le_mul_of_nonneg_left c (sq_nonneg _))

theorem triple {u v w : ℕ → ℝ} {t B : ℝ}
    (ht : 0 < t) (hu : t < 1) (a : Monotone u) (b : Monotone v) (c : Monotone w)
    (h : ∀ m, mix t (u m) (v m) (w m) ≤ B) :
    ∃ U V W, mix t U V W ≤ B ∧ ∀ m, u m ≤ U ∧ v m ≤ V ∧ w m ≤ W := by
  have x := sq_pos_of_pos ht
  have y := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) ht) (sub_pos.mpr hu)
  have z := sq_pos_of_pos (sub_pos.mpr hu)
  have A : BddAbove (Set.range u) := by
    refine ⟨(B - 2*t*(1-t)*v 0 - (1-t)^2*w 0)/t^2,Set.forall_mem_range.mpr fun m => ?_⟩
    rw [le_div_iff₀ x]
    have e := h m
    unfold mix at e
    linarith [mul_le_mul_of_nonneg_left (b (Nat.zero_le m)) y.le,
      mul_le_mul_of_nonneg_left (c (Nat.zero_le m)) z.le]
  have D : BddAbove (Set.range v) := by
    refine ⟨(B - t^2*u 0 - (1-t)^2*w 0)/(2*t*(1-t)),Set.forall_mem_range.mpr fun m => ?_⟩
    rw [le_div_iff₀ y]
    have e := h m
    unfold mix at e
    linarith [mul_le_mul_of_nonneg_left (a (Nat.zero_le m)) x.le,
      mul_le_mul_of_nonneg_left (c (Nat.zero_le m)) z.le]
  have G : BddAbove (Set.range w) := by
    refine ⟨(B - t^2*u 0 - 2*t*(1-t)*v 0)/(1-t)^2,Set.forall_mem_range.mpr fun m => ?_⟩
    rw [le_div_iff₀ z]
    have e := h m
    unfold mix at e
    linarith [mul_le_mul_of_nonneg_left (a (Nat.zero_le m)) x.le,
      mul_le_mul_of_nonneg_left (b (Nat.zero_le m)) y.le]
  refine ⟨⨆ m, u m,⨆ m, v m,⨆ m, w m,?_,fun m =>
    ⟨le_ciSup A m,le_ciSup D m,le_ciSup G m⟩⟩
  exact le_of_tendsto ((((tendsto_atTop_ciSup a A).const_mul (t^2)).add
    ((tendsto_atTop_ciSup b D).const_mul (2*t*(1-t)))).add
    ((tendsto_atTop_ciSup c G).const_mul ((1-t)^2))) (Eventually.of_forall h)

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (x y : C(X, ℂ)) {t B : ℝ}

theorem witness (ht : 0 < t) (hu : t < 1) (hb : feasible x y t B) :
    ∃ (p : Laws X) (U V W : ℝ), mix t U V W = minimum x y t ∧
      ∀ m, part x x m (p.1,p.1) ≤ U ∧ part x y m p ≤ V ∧ part y y m (p.2,p.2) ≤ W := by
  obtain ⟨p,h⟩ := attained x y ht.le hu.le hb
  obtain ⟨U,V,W,e,g⟩ := triple ht hu (part_mono x x (p.1,p.1)) (part_mono x y p)
    (part_mono y y (p.2,p.2)) h
  refine ⟨p,U,V,W,le_antisymm e (optimal x y ⟨p,fun m => ?_⟩),g⟩
  exact mix_mono ht.le hu.le (g m).1 (g m).2.1 (g m).2.2

theorem contact (ht : 0 < t) (hu : t < 1) (hb : feasible x y t B) :
    ∃ D C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s < 1 →
      minimum x y s ≤ minimum x y t + D*(s-t) + C*(s-t)^2 := by
  obtain ⟨p,U,V,W,e,g⟩ := witness x y ht hu hb
  refine ⟨2*t*U + 2*(1-2*t)*V - 2*(1-t)*W, |U-2*V+W|,abs_nonneg _,?_⟩
  intro s hs hs'
  have f : feasible x y s (mix s U V W) := ⟨p,fun m =>
    mix_mono hs.le hs'.le (g m).1 (g m).2.1 (g m).2.2⟩
  apply (optimal x y f).trans
  rw [← e]
  unfold mix
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (U-2*V+W)) (sq_nonneg (s-t))]

#print axioms witness
#print axioms contact
end
end Passive.Charge
