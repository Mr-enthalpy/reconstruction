import Passive.OvalPeak
import Passive.OvalDomain

namespace Passive.Charge
noncomputable section
open MeasureTheory Finset Quantile Real Arc
variable {a b η : ℝ}

theorem oval_wrap (η θ : ℝ) : Oval.outer η (wrap θ) = Oval.curve η θ := by
  change Oval.stretch η (arcY (wrap θ)) = _
  rw [(wraps (a := 0) (b := 1) θ).2]
  rfl

theorem maximum_oval (a b η : ℝ) (n j : ℕ) :
    (∀ t, pairs (sample (arcX a b) (Oval.outer η) (initial n j) t) ≤ Oval.maximumProduct a b η n j) ∧
    ∃ t, pairs (sample (arcX a b) (Oval.outer η) (initial n j) t) = Oval.maximumProduct a b η n j := by
  let S := initial n j
  let f := fun t : Fin n → Angle => pairs (sample (arcX a b) (Oval.outer η) S t)
  let g := fun t : Fin n → ℝ => pairs (fun i => (if i ∈ S then Arc.segment a b else (Oval.curve η)) (t i))
  have cont : Continuous f := by
    unfold f pairs sample
    fun_prop
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  have eq (u : Fin n → Angle) : f u = g (fun i => (u i).val) := by
    apply congrArg pairs
    funext i
    by_cases h : i ∈ S <;> simp [sample,chooseBlock,h,arcX,Oval.outer,Oval.stretch,Oval.curve,arcY]
  have bound (u : Fin n → ℝ) : g u ≤ f t := by
    have e : g u = f (fun i => wrap (u i)) := by
      apply congrArg pairs
      funext i
      by_cases h : i ∈ S <;> simp [sample,chooseBlock,h,(wraps (a := a) (b := b) (u i)).1,
        oval_wrap η (u i)]
    exact e.le.trans (ht (Set.mem_univ _))
  have sub (u : Fin n → Angle) : f u ≤ Oval.maximumProduct a b η n j :=
    (eq u).le.trans (le_ciSup (f := g) ⟨_,Set.forall_mem_range.mpr bound⟩ _)
  exact ⟨sub,t,le_antisymm (sub t) (ciSup_le bound)⟩

theorem empirical_oval (hl : 0 ≤ η) (hu : η ≤ 1) (ab : a < b) (n j m : ℕ) (hn : 2 ≤ n) (hj : j ≤ n) :
    ∃ p, cost (arcX a b) (Oval.outer η) (mass n j) m p ≤ -(log (Oval.maximumProduct a b η n j)/(n:ℝ)^2) + m/(n:ℝ) := by
  obtain ⟨t,ht⟩ := (maximum_oval a b η n j).2
  obtain ⟨p,hp⟩ := empirical_cost (arcX a b) (Oval.outer η) (by omega : 0 < n) (initial n j) t
  have eq := hp m
  rw [show (initial n j).card = j by simp [initial,min_eq_left hj]] at eq
  have pos : 0 < Oval.maximumProduct a b η n j := by
    obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
    have h := Oval.compare hl hu ab hj
    exact h.1.trans_le h.2.1
  refine ⟨p,?_⟩
  rw [eq,← ht,← neg_div]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (score_le (ht.symm ▸ pos) m) (sq_nonneg _)) _

theorem draw_oval (a b η : ℝ) (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n) :
    trialBound (arcX a b) (Oval.outer η) (mass n j) n (-(log (Oval.maximumProduct a b η n j)/(n:ℝ)^2)) := by
  have q := trial (arcX a b) (Oval.outer η) (by omega : 0 < n) (initial n j) (maximum_oval a b η n j).1
  rwa [show (initial n j).card = j by simp [initial,min_eq_left hj]] at q

#print axioms empirical_oval
#print axioms draw_oval
end
end Passive.Charge
