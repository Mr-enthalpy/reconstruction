import Passive.OvalMidpoint
import Passive.OvalDouble
import Passive.OvalPush

namespace Passive.Ellipse.Rim
noncomputable section
open Real MeasureTheory Set
variable {I J L : Rim}

theorem as_radius {M : Rim} {p q : M.X} (h : p ≤ q) (n : ℕ) :
    M.K n (p,q) = -log (max (exp (-(n:ℝ))) (radius p.val q.val)) := by
  change cut n (disk p.val q.val) p.val q.val = _
  rw [disk_cut n (sep (box p).1 (box p).2 (box q).1 (box q).2),
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show p.val ≤ q.val from h)),radius]

theorem swap_K (M : Rim) (p q : M.X) (n : ℕ) : M.K n (p,q) = M.K n (q,p) := by
  change cut n (disk p.val q.val) p.val q.val = cut n (disk q.val p.val) q.val p.val
  unfold cut disk
  rw [mul_comm p.val q.val,abs_sub_comm]

theorem mid_cost {x : U → I.X} {y : U → J.X} {z : U → L.X}
    (a : Monotone x) (b : Monotone y)
    (e : ∀ u, cayley (z u).val ^ 2 = cayley (x u).val * cayley (y u).val) (n : ℕ) :
    2 * (∫ p, evalPair z n p ∂pairLaw) ≤
      (∫ p, evalPair x (2*n) p ∂pairLaw) + (∫ p, evalPair y (2*n) p ∂pairLaw) := by
  have c : Monotone z := fun u v g => (ordered (a g) (b g) (e u) (e v)).1
  have r {M : Rim} {p q : M.X} (l : p ≤ q) : Box (radius p.val q.val) :=
    let f := radius_range (box p).1 (show p.val ≤ q.val from l) (box q).2
    ⟨f.1,f.2.trans (box q).2⟩
  have f (u v : U) (g : u ≤ v) : 2 * L.K n (z u,z v) ≤
      I.K (2*n) (x u,x v) + J.K (2*n) (y u,y v) := by
    rw [as_radius (c g),as_radius (a g),as_radius (b g),← sub_eq_add_neg]
    exact clipped_mean n (r (a g)) (r (b g)) (r (c g)).1
      (ordered (a g) (b g) (e u) (e v)).2
  have d (p : U × U) : 2 * evalPair z n p ≤
      evalPair x (2*n) p + evalPair y (2*n) p := by
    rcases le_total p.1 p.2 with l|l
    · exact f _ _ l
    unfold evalPair
    rw [swap_K L,swap_K I,swap_K J]
    exact f _ _ l
  have l := (pullLaw a (2*n)).1
  have m := (pullLaw b (2*n)).1
  have o := (pullLaw c n).1
  have g := integral_mono (o.const_mul 2) (l.add m) d
  simp only [Pi.add_apply,integral_const_mul,integral_add l m] at g
  exact g

theorem mid_energy (h : Bridge I J L) : 2 * L.V ≤ I.V + J.V := by
  obtain ⟨x,a,i⟩ := quantile_eq I
  obtain ⟨y,b,j⟩ := quantile_eq J
  choose z e using fun u => interpolate h (x u) (y u)
  have c : Monotone z := fun u v g => (ordered (a g) (b g) (e u) (e v)).1
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply lower
  refine ⟨uniform.map z,Measure.isProbabilityMeasure_map c.measurable.aemeasurable,fun n => ?_⟩
  have g := mid_cost a b e n
  rw [← (pullLaw c n).2,le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact g.trans (add_le_add (i _) (j _))

#print axioms mid_energy
end
end Passive.Ellipse.Rim
