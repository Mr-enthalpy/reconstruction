import Passive.PixelIntegral
import Passive.Crop
import Passive.ShiftRisk

/-! From a probability measure on the pixel to the finite-shift inputs. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Sensor Split Kernel
open MeasureTheory
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
  {d n : ℕ}

theorem pair_budget {g : ℤ → ℝ} {M : ℝ} (hp : 0 ≤ M)
    (err : ∀ j, |g j| ≤ M*pairWeight j) : Budget g (M*12) := by
  have shift₁ (k : ℤ) (n : ℕ) : ∑ i : Fin n, pairWeight (k+i.val) ≤ 12 := by
    simp only [pairWeight,show ∀ x : ℤ, k+x-1 = k-1+x from fun _ => by ring,
      show ∀ x : ℤ, k+x+1 = k+1+x from fun _ => by ring,sum_add_distrib]
    linarith [forward_sum (k-1) n,forward_sum (k+1) n]
  have shift₂ (k : ℤ) (n : ℕ) : ∑ i : Fin n, pairWeight (k-i.val) ≤ 12 := by
    simp only [pairWeight,show ∀ x : ℤ, k-x-1 = k-1-x from fun _ => by ring,
      show ∀ x : ℤ, k-x+1 = k+1-x from fun _ => by ring,sum_add_distrib]
    linarith [reverse_sum (k-1) n,reverse_sum (k+1) n]
  refine ⟨by positivity,fun k n => ⟨?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (shift₁ k n) hp)
    rw [mul_sum]
    exact sum_le_sum fun i _ => err _
  · apply le_trans _ (mul_le_mul_of_nonneg_left (shift₂ k n) hp)
    rw [mul_sum]
    exact sum_le_sum fun i _ => err _

def band (μ : Measure ℝ) (d : ℕ) (k : ℤ) :=
  crop d (d+1) (fun j => power μ (k+j))
def idealBand (d : ℕ) (k : ℤ) :=
  crop d (d+1) (fun j => spike (k+j))

theorem band_error (p : Supported μ h) (d : ℕ) (k : ℤ) :
    Cap (band μ d k-idealBand d k) (48*second μ) := by
  have hp := (moment_bounds p).1
  unfold band idealBand
  rw [← crop_sub,show 48*second μ = (8*second μ)*6 by ring]
  apply Budget.bound
  apply major k (by positivity)
  intro j
  linarith [power_error p (k+j)]

theorem cross_norm (p : Supported μ h) (d n : ℕ) :
    Cap (crop d n (cross μ)-crop d n profile) (216*h) := by
  have hp := (abs_nonneg _).trans (mean_le p)
  rw [← crop_sub,show 216*h=18*h*12 by ring]
  exact (pair_budget (by positivity : 0 ≤ 18*h) (g := fun i => cross μ i-profile i)
    (fun i => by linarith [cross_error p i])).bound _ _

theorem ideal_norm (d n : ℕ) : Cap (crop d n profile) 12 := by
  simpa using (pair_budget zero_le_one (g := profile) (fun i => by
    rw [one_mul];exact profile_bound i)).bound d n

theorem crop_embed (k : ℤ) (j : Fin d → Fin (d+1))
    (ok : ∀ i : Fin (d+1), ∀ a : Fin d, k+(i.val-a.val : ℤ) = 0 ↔ j a = i) :
    idealBand d k = embed j := by
  ext x i
  have eq := embed_dot j (source i) x
  rw [source,EuclideanSpace.inner_single_left] at eq
  simp only [map_one,one_mul,EuclideanSpace.single_apply] at eq
  rw [idealBand,apply_crop,eq]
  apply sum_congr rfl
  intro a _
  simp only [spike,ok,mul_comm]

theorem main_shift (d : ℕ) : idealBand d (-1) = (idealCamera d).base := by
  apply crop_embed
  intro i a
  change _ ↔ a.succ = i
  rw [← Fin.val_inj,Fin.val_succ]
  omega

theorem direct_shift (d : ℕ) : idealBand d 0 = (idealCamera d).slope := by
  apply crop_embed
  intro i a
  rw [← Fin.val_inj]
  change _ ↔ a.val = i.val
  omega

theorem profile_columns (d : ℕ) :
    Columns (idealBand (d+2) 1) (crop (d+2) (d+3) profile) := by
  constructor
  · ext i
    rw [idealBand,firstLight,crop_shift,spike,Fin.val_zero,if_neg (by omega)]
    rfl
  · ext i
    rw [idealBand,secondLight,crop_shift,spike,source,EuclideanSpace.single_apply]
    simp only [Fin.val_succ,Fin.val_zero,← Fin.val_inj]
    split_ifs <;> first | rfl | omega
  · ext i
    rw [firstLight,crop_shift,profile_kernel]
    change Coherent.kernel _ = Coherent.kernel i.val
    congr 1
  · ext i
    rw [secondLight,crop_shift,profile_kernel]
    change Coherent.kernel _ = Coherent.kernel (if i.val = 0 then 1 else i.val-1)
    congr 1
    rw [Fin.val_succ,Fin.val_zero]
    split <;> omega

#print axioms band_error
#print axioms cross_norm
#print axioms profile_columns
end
end Passive.Aperture
