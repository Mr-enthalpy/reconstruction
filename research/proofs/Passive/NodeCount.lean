import Passive.NodePotential

namespace Passive.Nodes
noncomputable section
open Real MeasureTheory Finset
variable {ι : Type} [Fintype ι] {v : ι → ℂ} {u L d : ℝ} {z : ℂ}

def radius (u : ℝ) := 2*exp (-2*u)

def depth (L d : ℝ) := (log 2 - log (max (radius L) d))/2

def count (v : ι → ℂ) (z : ℂ) (u : ℝ) :=
  ∑ i, if ‖z-v i‖ ≤ radius u then (1:ℝ) else 0

theorem rpos (u : ℝ) : 0 < radius u := by unfold radius; positivity

theorem rlog (u : ℝ) : log (radius u) = log 2 - 2*u := by
  rw [radius,log_mul (by norm_num) (by positivity),log_exp]
  ring

theorem depth_interval (hl : 0 ≤ L) (hd : d ≤ 2) :
    0 ≤ depth L d ∧ depth L d ≤ L := by
  have g := (rpos L).trans_le (le_max_left _ d)
  have h := log_le_log (rpos L) (le_max_left _ d)
  have r : radius L ≤ 2 := (log_le_log_iff (rpos L) (by norm_num)).mp (by rw [rlog]; linarith)
  have u := log_le_log g (max_le r hd)
  rw [rlog] at h
  unfold depth
  constructor <;> linarith

theorem inside_iff (hl : u ≤ L) :
    d ≤ radius u ↔ u ≤ depth L d := by
  have w : radius L ≤ radius u := (log_le_log_iff (rpos L) (rpos u)).mp (by
    rw [rlog,rlog];linarith)
  rw [← show max (radius L) d ≤ radius u ↔ d ≤ radius u by simp [w],
    ← log_le_log_iff ((rpos L).trans_le (le_max_left ..)) (rpos u),rlog]
  unfold depth
  constructor <;> intro h <;> linarith

theorem integral_count (hl : 0 ≤ L) (hv : ∀ i, ‖z-v i‖ ≤ 2) :
    IntegrableOn (count v z) (Set.Ioc 0 L) ∧
    potential (radius L) v z =
      Fintype.card ι * log 2 - 2*(∫ u in Set.Ioc 0 L, count v z u) := by
  let f (i : ι) := (Set.Ioc 0 (depth L ‖z-v i‖)).indicator (fun _ => (1:ℝ))
  have int (i : ι) : Integrable (f i) volume := by
    unfold f
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have eq : count v z =ᵐ[volume.restrict (Set.Ioc 0 L)] fun u => ∑ i, f i u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply sum_congr rfl
    intro i _
    simp [f,Set.indicator,hu.1,inside_iff hu.2]
  have localInt (i) : Integrable (f i) (volume.restrict (Set.Ioc 0 L)) :=
    (int i).restrict
  refine ⟨(integrable_finset_sum _ (fun i _ => localInt i)).congr eq.symm,?_⟩
  have val (i) : (∫ u in Set.Ioc 0 L, f i u) = depth L ‖z-v i‖ := by
    obtain ⟨l,h⟩ := depth_interval hl (hv i)
    unfold f
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right h)]
    simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal l]
  rw [integral_congr_ae eq,integral_finset_sum _ (fun i _ => localInt i)]
  simp_rw [val]
  have c : (Fintype.card ι:ℝ)*log 2 = ∑ _i : ι, log 2 := by simp
  rw [c,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold depth
  ring

#print axioms integral_count
end
end Passive.Nodes
