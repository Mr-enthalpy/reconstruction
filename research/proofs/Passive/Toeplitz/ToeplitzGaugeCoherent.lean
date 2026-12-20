import Passive.Toeplitz.ToeplitzGaugeDirections
import Mathlib.Algebra.Module.Submodule.Union
open scoped ComplexConjugate
namespace Passive.Toeplitz
noncomputable section
namespace Gauge

abbrev NZ {ι : Type*} (s : ι → ℂ) := {i : ι // s i ≠ 0}

lemma nzNonempty {ι : Type*} [Fintype ι] {s : ι → ℂ}
    (hnz : ∃ i, s i ≠ 0) : (Finset.univ : Finset (NZ s)).Nonempty := by
  obtain ⟨i, hi⟩ := hnz
  exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩

def coherentQ {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) (z : ℂ) : ℝ :=
  Finset.univ.inf' (nzNonempty hnz) (fun i : NZ s => lineValue (s i) z)

lemma coherentQ_nonneg {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) (z : ℂ) : 0 ≤ coherentQ s hnz z := by
  apply Finset.le_inf'
  intro i hi
  exact div_nonneg (abs_nonneg _) (norm_nonneg _)

lemma lineValue_zero (a : ℂ) : lineValue a 0 = 0 := by simp [lineValue, lineMap]

lemma coherentQ_vanish {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) (i : ι) : coherentQ s hnz (s i) = 0 := by
  apply le_antisymm
  · rw [coherentQ]
    by_cases hi : s i = 0
    · obtain ⟨j, hj⟩ := hnz
      have hle := Finset.inf'_le (fun k : NZ s => lineValue (s k) (s i))
          (Finset.mem_univ (⟨j, hj⟩ : NZ s))
      simpa [lineValue_zero, hi] using hle
    · simpa [lineValue, lineMap_self] using
        (Finset.inf'_le (fun k : NZ s => lineValue (s k) (s i))
          (Finset.mem_univ (⟨i, hi⟩ : NZ s)))
  · exact coherentQ_nonneg s hnz _

lemma coherentQ_lip {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) (u v : ℂ) :
    |coherentQ s hnz u - coherentQ s hnz v| ≤ ‖u-v‖ := by
  have hsub : ∀ a b : ℂ, coherentQ s hnz a - coherentQ s hnz b ≤ ‖a-b‖ := by
    intro a b
    unfold coherentQ
    obtain ⟨i, hi, hib⟩ := Finset.exists_mem_eq_inf' (nzNonempty hnz)
      (fun j : NZ s => lineValue (s j) b)
    calc
      (Finset.univ.inf' _ (fun j : NZ s => lineValue (s j) a)) -
          (Finset.univ.inf' _ (fun j : NZ s => lineValue (s j) b)) =
          (Finset.univ.inf' _ (fun j : NZ s => lineValue (s j) a)) - lineValue (s i) b := by rw [hib]
      _ ≤ lineValue (s i) a - lineValue (s i) b := by
        gcongr
        exact Finset.inf'_le (fun j : NZ s => lineValue (s j) a) (Finset.mem_univ i)
      _ ≤ ‖a-b‖ := by exact (le_abs_self _).trans (lineValue_lip i.property a b)
  rw [abs_le]
  constructor
  · have h := hsub v u
    rw [← neg_le_neg_iff]
    simpa [norm_sub_rev] using h
  · exact hsub u v

lemma coherentQ_witness {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) : ∃ z, 0 < coherentQ s hnz z := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ i : NZ s, lineMap (s i) z ≠ 0 := by
    apply Module.Dual.exists_forall_ne_zero_of_forall_exists
    intro i
    refine ⟨Complex.I * s i, ?_⟩
    change (conj (s i) * (Complex.I * s i)).im ≠ 0
    have heq : conj (s i) * (Complex.I * s i) =
        Complex.I * (Complex.normSq (s i) : ℂ) := by
      calc
        conj (s i) * (Complex.I * s i) = Complex.I * (conj (s i) * s i) := by ring
        _ = Complex.I * (Complex.normSq (s i) : ℂ) := by
          rw [← Complex.mul_conj]
          rw [mul_comm (conj (s i)) (s i)]
    rw [heq]
    simpa [Complex.normSq_eq_zero] using i.property
  unfold coherentQ
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' (nzNonempty hnz)
    (fun j : NZ s => lineValue (s j) z)
  refine ⟨z, ?_⟩
  rw [hEq]
  exact div_pos (abs_pos.mpr (hz i)) (norm_pos_iff.mpr i.property)

lemma coherentQ_scale {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    coherentQ s hnz ((t : ℂ) * z) = t * coherentQ s hnz z := by
  unfold coherentQ
  have hline : ∀ i : NZ s,
      lineValue (s i) ((t : ℂ) * z) = t * lineValue (s i) z := by
    intro i
    dsimp [lineValue]
    have hmap : lineMap (s i) ((t : ℂ) * z) = t * lineMap (s i) z := by
      change (conj (s i) * ((t : ℂ) * z)).im = t * (conj (s i) * z).im
      simp
      ring
    rw [hmap]
    simp [abs_mul, abs_of_nonneg ht]
    ring
  simp_rw [hline]
  apply le_antisymm
  · obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' (nzNonempty hnz)
      (fun j : NZ s => lineValue (s j) z)
    rw [hEq]
    exact Finset.inf'_le (fun j : NZ s => t * lineValue (s j) z) (Finset.mem_univ i)
  · apply Finset.le_inf'
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun j : NZ s => lineValue (s j) z) (Finset.mem_univ i)) ht

def coherentPerturbation {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hnz : ∃ i, s i ≠ 0) : Perturbation s where
  q := coherentQ s hnz
  L := 1
  L_nonneg := by norm_num
  nonneg := coherentQ_nonneg s hnz
  lip := by intro u v; simpa using coherentQ_lip s hnz u v
  scale := coherentQ_scale s hnz
  vanish := coherentQ_vanish s hnz
  witness := coherentQ_witness s hnz

def normPerturbation {ι : Type*} [Fintype ι] (s : ι → ℂ)
    (hs : ∀ i, s i = 0) : Perturbation s where
  q := norm
  L := 1
  L_nonneg := by norm_num
  nonneg := norm_nonneg
  lip := by
    intro u v
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le u v
  scale := by
    intro t ht z
    rw [norm_mul]
    simp [Complex.norm_real, abs_of_nonneg ht]
  vanish := by
    intro i
    simp [hs i]
  witness := ⟨1, by norm_num⟩

def CoherentObs {ι : Type*} (s u v : ι → ℂ) (G : Gauge) : ι → ℝ :=
  fun i => ‖u i * (G.ρ (s i) : ℂ) + v i‖ ^ 2

lemma coherentPerturb_obs {ι : Type*} [Fintype ι] (s u v : ι → ℂ)
    (G : Gauge) (Q : Perturbation s) (ε : ℝ) (εp : 0 ≤ ε) :
    CoherentObs s u v (perturb G Q ε εp) = CoherentObs s u v G := by
  funext i
  simp [CoherentObs, perturb, Q.vanish]

theorem coherent_arbitrary_direction_collision {ι : Type*} [Fintype ι]
    (G : Gauge) (s u v : ι → ℂ) (hnz : ∃ i, s i ≠ 0)
    (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge,
      CoherentObs s u v H = CoherentObs s u v G ∧ H.ρ ≠ G.ρ := by
  refine ⟨perturb G (coherentPerturbation s hnz) ε εp.le, ?_, ?_⟩
  · exact coherentPerturb_obs s u v G (coherentPerturbation s hnz) ε εp.le
  · exact perturb_distinct G (coherentPerturbation s hnz) ε εp

theorem coherent_zero_direction_collision {ι : Type*} [Fintype ι]
    (G : Gauge) (s u v : ι → ℂ) (hs : ∀ i, s i = 0)
    (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge,
      CoherentObs s u v H = CoherentObs s u v G ∧ H.ρ ≠ G.ρ := by
  refine ⟨perturb G (normPerturbation s hs) ε εp.le, ?_, ?_⟩
  · exact coherentPerturb_obs s u v G (normPerturbation s hs) ε εp.le
  · exact perturb_distinct G (normPerturbation s hs) ε εp

theorem coherent_finite_collision {ι : Type*} [Fintype ι]
    (G : Gauge) (s u v : ι → ℂ) (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge,
      CoherentObs s u v H = CoherentObs s u v G ∧ H.ρ ≠ G.ρ := by
  by_cases hs : ∀ i, s i = 0
  · exact coherent_zero_direction_collision G s u v hs ε εp
  · push_neg at hs
    exact coherent_arbitrary_direction_collision G s u v hs ε εp

end Gauge
end
end Passive.Toeplitz
