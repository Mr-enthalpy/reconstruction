import Passive.Toeplitz.ToeplitzGaugeFinite
import Mathlib.Algebra.Module.Submodule.Union

open scoped ComplexConjugate

namespace Passive.Toeplitz
noncomputable section

namespace Gauge

def lineMap (a : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (conj a * z).im
  map_add' x y := by simp [mul_add]
  map_smul' r z := by
    change (conj a * ((r : ℂ) * z)).im = r * (conj a * z).im
    simp
    ring

lemma lineMap_self (a : ℂ) : lineMap a a = 0 := by
  change (conj a * a).im = 0
  rw [mul_comm, Complex.mul_conj]
  simp

def lineValue (a z : ℂ) : ℝ := |lineMap a z| / ‖a‖

lemma lineValue_lip {a : ℂ} (ha : a ≠ 0) (u v : ℂ) :
    |lineValue a u - lineValue a v| ≤ ‖u-v‖ := by
  have hn : |‖lineMap a u‖ - ‖lineMap a v‖| ≤ ‖lineMap a u - lineMap a v‖ := by
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (lineMap a u) (lineMap a v)
  have hd : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbound : ‖lineMap a (u-v)‖ ≤ ‖a‖ * ‖u-v‖ := by
    change |(conj a * (u-v)).im| ≤ ‖a‖ * ‖u-v‖
    calc
      |(conj a * (u-v)).im| ≤ ‖conj a * (u-v)‖ := Complex.abs_im_le_norm _
      _ = ‖a‖ * ‖u-v‖ := by simp
  calc
    |lineValue a u - lineValue a v| =
        |(|lineMap a u| - |lineMap a v|) / ‖a‖| := by
          congr 1
          dsimp [lineValue]
          ring
    _ = |(|lineMap a u| - |lineMap a v|)| / ‖a‖ := by
      rw [abs_div, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖lineMap a u - lineMap a v‖ / ‖a‖ :=
      div_le_div_of_nonneg_right hn (norm_nonneg _)
    _ = ‖lineMap a (u-v)‖ / ‖a‖ := by rw [← map_sub]
    _ ≤ ‖u-v‖ := by
      apply (div_le_iff₀ hd).2
      nlinarith [hbound]

def directionalQ {n : ℕ} (s : Fin n → ℂ) (hn : 0 < n) (z : ℂ) : ℝ :=
  Finset.univ.inf' (by exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (fun i => lineValue (s i) z)

lemma directionalQ_nonneg {n : ℕ} (s : Fin n → ℂ) (hn : 0 < n) (z : ℂ) :
    0 ≤ directionalQ s hn z := by
  apply Finset.le_inf'
  intro i hi
  exact div_nonneg (abs_nonneg _) (norm_nonneg _)

lemma directionalQ_vanish {n : ℕ} (s : Fin n → ℂ) (hn : 0 < n) (i : Fin n) :
    directionalQ s hn (s i) = 0 := by
  apply le_antisymm
  · rw [directionalQ]
    simpa [lineValue, lineMap_self] using
      (Finset.inf'_le (fun j => lineValue (s j) (s i)) (Finset.mem_univ i))
  · exact directionalQ_nonneg s hn _

lemma directionalQ_lip {n : ℕ} (s : Fin n → ℂ) (hs : ∀ i, s i ≠ 0)
    (hn : 0 < n) (u v : ℂ) :
    |directionalQ s hn u - directionalQ s hn v| ≤ ‖u-v‖ := by
  have hsub : ∀ a b : ℂ, directionalQ s hn a - directionalQ s hn b ≤ ‖a-b‖ := by
    intro a b
    unfold directionalQ
    obtain ⟨i, hi, hib⟩ := Finset.exists_mem_eq_inf'
      (by exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      (fun j => lineValue (s j) b)
    calc
      (Finset.univ.inf' _ (fun j => lineValue (s j) a)) -
          (Finset.univ.inf' _ (fun j => lineValue (s j) b)) =
          (Finset.univ.inf' _ (fun j => lineValue (s j) a)) - lineValue (s i) b := by rw [hib]
      _ ≤ lineValue (s i) a - lineValue (s i) b := by
        gcongr
        exact Finset.inf'_le (fun j => lineValue (s j) a) (Finset.mem_univ i)
      _ ≤ ‖a-b‖ := by
        exact (le_abs_self _).trans (lineValue_lip (hs i) a b)
  rw [abs_le]
  constructor
  · have h := hsub v u
    have hnrm : ‖v-u‖ = ‖u-v‖ := by rw [norm_sub_rev]
    rw [← neg_le_neg_iff]
    simpa [hnrm] using h
  · exact hsub u v

lemma directionalQ_witness {n : ℕ} (s : Fin n → ℂ) (hs : ∀ i, s i ≠ 0)
    (hn : 0 < n) : ∃ z, 0 < directionalQ s hn z := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ i, lineMap (s i) z ≠ 0 := by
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
    simpa [Complex.normSq_eq_zero] using hs i
  unfold directionalQ
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf'
    (by exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (fun j => lineValue (s j) z)
  refine ⟨z, ?_⟩
  rw [hEq]
  exact div_pos (abs_pos.mpr (hz i)) (norm_pos_iff.mpr (hs i))

lemma directionalQ_scale {n : ℕ} (s : Fin n → ℂ) (hn : 0 < n)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    directionalQ s hn ((t : ℂ) * z) = t * directionalQ s hn z := by
  unfold directionalQ
  have hline : ∀ i : Fin n,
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
  · obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf'
      (by exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      (fun j => lineValue (s j) z)
    rw [hEq]
    exact Finset.inf'_le (fun j => t * lineValue (s j) z) (Finset.mem_univ i)
  · apply Finset.le_inf'
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun j => lineValue (s j) z) (Finset.mem_univ i)) ht

def directionalPerturbation {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) (hn : 0 < n) : Perturbation s where
  q := directionalQ s hn
  L := 1
  L_nonneg := by norm_num
  nonneg := directionalQ_nonneg s hn
  lip := by
    intro u v
    simpa using directionalQ_lip s hs hn u v
  scale := directionalQ_scale s hn
  vanish := directionalQ_vanish s hn
  witness := directionalQ_witness s hs hn

theorem arbitrary_direction_collision {n : ℕ} (G : Gauge) (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) (hn : 0 < n) (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge,
      Obs s H = Obs s G ∧ H.ρ ≠ G.ρ := by
  exact finite_observation_collision G (directionalPerturbation s hs hn) ε εp

end Gauge
end
end Passive.Toeplitz
