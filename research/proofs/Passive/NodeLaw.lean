import Passive.NodeMass

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Arc
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b C A B : ℝ} {n k m : ℕ}

omit [IsProbabilityMeasure μ] in
theorem in_interval (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {x : ℝ} (hx : supported μ x) :
    x ∈ Icc a b := by
  have near (y : ℝ) (hy : y < x) : ∃ t ∈ Ioc y x, t ∈ Icc a b := by
    by_contra! e
    have z := ae_iff.mp hμ
    have q : μ (Ioc y x) = 0 := measure_mono_null (fun t ht => e t ht) z
    exact (hx y hy).ne' (by simp [measureReal_def,q])
  constructor
  · obtain ⟨_,p,q⟩ := near (x-1) (by linarith)
    exact q.1.trans p.2
  · by_contra! e
    obtain ⟨_,p,q⟩ := near b e
    exact p.1.not_ge q.2

theorem grid (lo : 0 ≤ a) (hi : b ≤ 1/4) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {j l : ℕ} (size : (j = k ∧ l = m+1) ∨ (j = k+1 ∧ l = m)) :
    Grid k m (mid μ j) (fun i => chart (mid ν l i)) (masses μ axis) (masses ν chart) := by
  refine ⟨size,?_,fun _ => on_circle _,quantile_sample (g := axis) μ j (fun z _ => axis_cut z),
    quantile_sample (g := chart) ν l (fun z _ => circle_cut z)⟩
  intro i
  have p := in_interval hμ ((constructed μ j).2 i)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo.trans p.1)]
  exact p.2.trans hi

theorem theorem16_measure (hn : n = k+1+m) (lo : 0 ≤ a) (hi : b ≤ 1/4)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hc : 0 ≤ C) (small : Small k m μ ν C)
    (line : ∀ t ∈ Icc a b, actual k m μ ν (axis t) = A)
    (circle : ∀ θ, actual k m μ ν (unitCircle θ) ≤ B)
    (touch : ∀ x, supported ν x → B ≤ actual k m μ ν (chart x)) :
    exp (A-B)/(((k:ℝ)+1)*loss (C*√2)) ≤ best (Icc a b) k n ∧
    best (Icc a b) k n ≤ fixed (Icc a b) n (mid μ k) ∧
    fixed (Icc a b) n (mid μ k) ≤ ((m:ℝ)+1)*(√(n:ℝ)*(exp (A-B)*loss (C*√2))) := by
  have box (x : ℝ) (hx : x ∈ Icc a b) : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo.trans hx.1)]
    linarith [hx.2]
  have u (x) (hx : x ∈ Icc a b) : ‖axis x‖ ≤ 1 := by
    rw [axis,norm_neg]
    exact box x hx
  have h := actual_eq small (hμ.mono u)
  apply theorem16_profile hn (grid lo hi hμ ν (Or.inl ⟨rfl,rfl⟩))
    (grid lo hi hμ ν (Or.inr ⟨rfl,rfl⟩)) (by positivity) small.profile box
    (fun i => in_interval hμ ((constructed μ _).2 i))
  · exact fun t ht => (h _ (u t ht)).trans (line t ht)
  · intro θ
    rw [h _ (by simp [unitCircle,Complex.norm_exp])]
    exact circle θ
  · intro i
    exact (touch _ ((constructed ν _).2 i)).trans_eq (h _ (on_circle _).le).symm

#print axioms grid
#print axioms theorem16_measure
end
end Passive.Nodes
