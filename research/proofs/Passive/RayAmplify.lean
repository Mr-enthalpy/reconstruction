import Passive.RayGrid

namespace Passive.Ray
noncomputable section
open Real Set Period Filter Topology
variable {r s t x y : ℝ} {k : ℕ}

theorem rho_symm (x y : ℝ) : rho x y = rho y x := by
  rw [rho,rho,mul_comm y,abs_div,abs_div,abs_sub_comm x]

theorem rho_nn (x y : ℝ) : 0 ≤ rho x y := abs_nonneg _

theorem Step.square (h : Step r s) (e : x ∈ Icc 0 r) :
    (recenter s x)^2 ∈ Icc 0 (s^2) := by
  have v := abs_le.mpr (h.forward e)
  exact ⟨sq_nonneg _,by nlinarith [sq_abs (recenter s x),abs_nonneg (recenter s x)]⟩

theorem Step.roots (h : Step r s) (e : t ∈ Icc 0 (s^2)) :
    undo s (√t) ∈ Icc 0 r ∧ undo s (-√t) ∈ Icc 0 r ∧
    ∀ y ∈ Icc 0 r, rho (undo s (√t)) y * rho (undo s (-√t)) y = rho t ((recenter s y)^2) := by
  have a := h.a
  have b : √t ≤ s := sqrt_le_iff.mpr ⟨a.le,e.2⟩
  have c := sqrt_nonneg t
  obtain ⟨p,l⟩ := h.reverse (t := √t) ⟨by linarith,b⟩
  obtain ⟨q,m⟩ := h.reverse (t := -√t) ⟨by linarith,by linarith⟩
  refine ⟨p,q,fun y hy => ?_⟩
  rw [← h.isometry p hy,← h.isometry q hy,l,m,fold_pair,sq_sqrt e.1]

theorem amplify (d : ℕ) (p : 0 < r) (q : r < 1) {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 r) {M : ℝ} (m : 0 ≤ M)
    (b : ∀ x ∈ Icc 0 r, ∏ i, rho x (u i) ≤ M) :
    exp (-(k:ℝ)*ratio r-dropCost k/2^d) ≤ M := by
  induction d generalizing r u M with
  | zero =>
    obtain ⟨x,h,l⟩ := coarse p q hu
    simpa using l.trans (b x h)
  | succ d ih =>
    obtain ⟨s,h⟩ := step_exists p q
    have u' (i : Fin k) := h.square (hu i)
    have w (t : ℝ) (e : t ∈ Icc 0 (s^2)) : ∏ i, rho t ((recenter s (u i))^2) ≤ M*M := by
      obtain ⟨l,j,f⟩ := h.roots e
      apply le_trans _ (mul_le_mul (b _ l) (b _ j)
        (Finset.prod_nonneg fun _ _ => rho_nn _ _) m)
      rw [← Finset.prod_mul_distrib]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => (f _ (hu i)).symm)
    have g := ih (pow_pos h.a 2) (by nlinarith [h.a,h.b]) u' (mul_nonneg m m) w
    rw [h.double] at g
    apply le_of_sq_le_sq _ m
    rw [sq,← exp_add,sq M,pow_succ,← div_div]
    convert g using 2
    ring

theorem rho_continuous (q : r < 1) {T : Type} [TopologicalSpace T]
    {D : Set T} {f g : T → ℝ} (a : ContinuousOn f D) (b : ContinuousOn g D)
    (u : ∀ t ∈ D, f t ∈ Icc 0 r) (v : ∀ t ∈ D, g t ∈ Icc 0 r) :
    ContinuousOn (fun t => rho (f t) (g t)) D :=
  ((a.sub b).div (continuousOn_const.sub (b.mul a))
    fun t ht => (denom_pos q (u t ht) (v t ht)).ne').abs

theorem any_nodes (p : 0 < r) (q : r < 1) {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 r) :
    ∃ x ∈ Icc 0 r, exp (-(k:ℝ)*ratio r) ≤ ∏ i, rho x (u i) := by
  have c : ContinuousOn (fun x => ∏ i, rho x (u i)) (Icc 0 r) :=
    continuousOn_finset_prod _ fun i _ =>
      rho_continuous q continuousOn_id continuousOn_const (fun _ h => h) (fun _ _ => hu i)
  obtain ⟨x,h,w⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.le) c
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop
    (dropCost k)
  have v := ((tendsto_const_nhds (x := -(k:ℝ)*ratio r)).sub t).rexp
  rw [sub_zero] at v
  refine ⟨x,h,le_of_tendsto v (Eventually.of_forall fun d =>
    amplify d p q hu (Finset.prod_nonneg fun _ _ => rho_nn _ _) (fun _ a => w a))⟩

#print axioms any_nodes
end
end Passive.Ray
