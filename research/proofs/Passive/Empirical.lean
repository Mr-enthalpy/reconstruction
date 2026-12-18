import Passive.CappedPairs

namespace Passive.Charge
noncomputable section
open MeasureTheory Finset Quantile
variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (x y : C(X, ℂ))

def chooseBlock {Y : Type} (S : Finset (Fin n)) (u v : Y) (i : Fin n) :=
  if i ∈ S then u else v

def sample (S : Finset (Fin n)) (t : Fin n → X) :=
  fun i => chooseBlock S x y i (t i)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem empirical [MeasurableSingletonClass X] (hn : 0 < n)
    (S : Finset (Fin n)) (t : Fin n → X) :
    ∃ μ : ProbabilityMeasure X, ∀ f : X → ℝ,
      S.card * (∫ a, f a ∂(μ : Measure X)) = ∑ i ∈ S, f (t i) := by
  by_cases e : S = ∅
  · exact ⟨⟨Measure.dirac (t ⟨0,hn⟩),by infer_instance⟩,by simp [e]⟩
  have p : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  let μ := (S.card : ENNReal)⁻¹ • ∑ i ∈ S, Measure.dirac (t i)
  have prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ,Measure.finset_sum_apply,ENNReal.inv_mul_cancel, p.ne']
  refine ⟨⟨μ,prob⟩,fun f => ?_⟩
  change S.card * (∫ a, f a ∂μ) = _
  unfold μ
  rw [integral_smul_measure,integral_finset_sum_measure
    (μ := fun i => Measure.dirac (t i)) (f := f) (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem empirical_pair {S T : Finset (Fin n)} {μ ν : ProbabilityMeasure X}
    {t : Fin n → X}
    (h : ∀ f : X → ℝ, S.card * (∫ a, f a ∂(μ : Measure X)) = ∑ i ∈ S, f (t i))
    (g : ∀ f : X → ℝ, T.card * (∫ a, f a ∂(ν : Measure X)) = ∑ i ∈ T, f (t i)) (m : ℕ) :
    (T.card:ℝ) * (S.card * part x y m (μ,ν)) =
      ∑ i ∈ S, ∑ j ∈ T, cap m (x (t i)) (y (t j)) := by
  rw [part,ProbabilityMeasure.toMeasure_prod,integral_prod _ ((kernel x y m).continuous
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h,mul_sum]
  exact sum_congr rfl fun i _ => g (fun b => kernel x y m (t i,b))

omit [BorelSpace X] in
theorem part_rev (m : ℕ) (μ ν : ProbabilityMeasure X) :
    part y x m (ν,μ) = part x y m (μ,ν) := by
  unfold part
  simp only [ProbabilityMeasure.toMeasure_prod]
  rw [← integral_prod_swap (μ := (μ : Measure X)) (ν := (ν : Measure X)) (kernel x y m)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => cap_symm _ _ _)

theorem blocks (S : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) = (∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, f i j) +
      ((∑ i ∈ Sᶜ, ∑ j ∈ S, f i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, f i j)) := by
  simp only [← sum_add_distrib,sum_add_sum_compl]

theorem empirical_cost (hn : 0 < n) (S : Finset (Fin n)) (t : Fin n → X) :
    ∃ p, ∀ m, cost x y (mass n S.card) m p =
      score m (sample x y S t)/(n:ℝ)^2 + m/(n:ℝ) := by
  obtain ⟨μ,h⟩ := empirical hn S t
  obtain ⟨ν,g⟩ := empirical hn Sᶜ t
  refine ⟨(μ,ν),fun m => ?_⟩
  let z := sample x y S t
  have eq := blocks S (fun i j => cap m (z i) (z j))
  rw [full_score] at eq
  have left (i) (hi : i ∈ S) : z i = x (t i) := by simp [z,sample,chooseBlock,hi]
  have right (i) (hi : i ∈ Sᶜ) : z i = y (t i) := by simp [z,sample,chooseBlock,mem_compl.mp hi]
  have reduce {L R : Finset (Fin n)} {u v : C(X, ℂ)}
      (hl : ∀ i ∈ L, z i = u (t i)) (hr : ∀ i ∈ R, z i = v (t i)) :
      (∑ i ∈ L, ∑ j ∈ R, cap m (z i) (z j)) =
      ∑ i ∈ L, ∑ j ∈ R, cap m (u (t i)) (v (t j)) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hl i hi,hr j hj]
  rw [reduce left left,reduce left right,reduce right left,reduce right right] at eq
  rw [← empirical_pair x x h h,← empirical_pair x y h g,
    ← empirical_pair y x g h,← empirical_pair y y g g,part_rev x y] at eq
  rw [card_compl,Fintype.card_fin,Nat.cast_sub (card_finset_fin_le S)] at eq
  unfold cost mix mass
  have ne : (n:ℝ) ≠ 0 := by positivity
  change _ = score m z / (n:ℝ)^2 + m/(n:ℝ)
  field_simp
  linarith

#print axioms empirical_cost
end
end Passive.Charge
