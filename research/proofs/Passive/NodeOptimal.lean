import Passive.NodeSharp

namespace Passive.Nodes
noncomputable section
open Finset Polynomial Leak Module
variable {k : ℕ} {p : ℝ[X]} {v : Fin (k+1) → ℝ} {s : Fin k → ℝ} {D : Set ℝ}

theorem hyperplane (hp : p.natDegree < k+1) (hs : Function.Injective s)
    (roots : ∀ i, p.eval (-s i) = 0) (hn : 0 < len (vec (k+1) p)) :
    LinearMap.range (synthesis (k+1) s) = LinearMap.ker (test (vec (k+1) p)) := by
  let c := vec (k+1) p
  have lt : LinearMap.ker (test c) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have f : c ∈ LinearMap.ker (test c) := by rw [e]; trivial
    have q : len c ^ 2 = 0 := by
      rw [sq]
      simpa [test,dot,E,pow_two] using LinearMap.mem_ker.mp f
    exact hn.ne' (sq_eq_zero_iff.mp q)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,synth_pair hp]
    simp [roots]
  · have h := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top] at h
    rw [LinearMap.finrank_range_of_inj (synthesis_injective hs)]
    simpa [V,c,Nat.lt_succ_iff] using h

theorem project (hp : p.natDegree < k+1) (hs : Function.Injective s)
    (roots : ∀ i, p.eval (-s i) = 0) (hn : 0 < len (vec (k+1) p)) (t : ℝ) :
    ∃ x, len (Long.powers (k+1) t - synthesis (k+1) s x) =
      |p.eval (-t)| / len (vec (k+1) p) := by
  let c := vec (k+1) p
  let z := p.eval (-t) / len c ^ 2
  have hc : 0 < len c := hn
  have eq : test c c = len c ^ 2 := by simp [test,dot,sq,E,pow_two]
  have h : Long.powers (k+1) t - z • c ∈ LinearMap.range (synthesis (k+1) s) := by
    rw [hyperplane hp hs roots hn,LinearMap.mem_ker,map_sub,test_eval hp,map_smul]
    change _ - z * test c c = 0
    rw [eq,sub_eq_zero]
    exact (div_mul_cancel₀ _ (by positivity : len c ^ 2 ≠ 0)).symm
  obtain ⟨x,hx⟩ := h
  refine ⟨x,?_⟩
  rw [hx,sub_sub_cancel,Leak.scale]
  change |p.eval (-t) / len c ^ 2| * len c = |p.eval (-t)| / len c
  rw [abs_div,abs_of_pos (by positivity : 0 < len c ^ 2)]
  field_simp

theorem exact_width (hv : StrictAnti v) (neg : ∀ i, v i ≤ 0) (inside : ∀ i, -v i ∈ D)
    (hp : p.natDegree < k+1) (alt : ∀ i, p.eval (v i) = (-1:ℝ)^i.val)
    (hs : Function.Injective s) (roots : ∀ i, p.eval (-s i) = 0)
    (bd : ∀ t ∈ D, |p.eval (-t)| ≤ 1) :
    0 < len (vec (k+1) p) ∧
    best D k (k+1) = 1 / len (vec (k+1) p) ∧
    fixed D (k+1) s = best D k (k+1) := by
  have hn : 0 < len (vec (k+1) p) := by
    refine (pos _).lt_of_ne fun h => ?_
    have e := test_eval hp (-v 0)
    rw [neg_neg,alt,zero_of _ h.symm] at e
    simp [test,dot] at e
  have g : achieves D (synthesis (k+1) s) (1 / len (vec (k+1) p)) := by
    refine ⟨by positivity,fun t ht => ?_⟩
    obtain ⟨x,h⟩ := project hp hs roots hn t
    exact ⟨x,h.trans_le (div_le_div_of_nonneg_right (bd t ht) hn.le)⟩
  have l : 1 / len (vec (k+1) p) ≤ best D k (k+1) := by
    apply le_csInf (show {r | ∃ A : V k →ₗ[ℝ] V (k+1), achieves D A r}.Nonempty from ⟨_,_,g⟩)
    rintro r ⟨A,hr,h⟩
    exact (div_le_iff₀ hn).mpr (sharp_lower hv neg hp alt hr (fun i => h _ (inside i)))
  have u : fixed D (k+1) s ≤ 1 / len (vec (k+1) p) :=
    csInf_le ⟨0,fun _ h => h.1⟩ g
  have m : best D k (k+1) ≤ fixed D (k+1) s := by
    apply le_csInf (show {r | achieves D (synthesis (k+1) s) r}.Nonempty from ⟨_,g⟩)
    intro r h
    exact csInf_le ⟨0,fun _ ⟨_,a⟩ => a.1⟩ ⟨_,h⟩
  exact ⟨hn,le_antisymm (m.trans u) l,le_antisymm (u.trans l) m⟩

#print axioms hyperplane
#print axioms project
#print axioms exact_width
end
end Passive.Nodes
