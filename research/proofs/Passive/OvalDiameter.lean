import Passive.OvalPair
import Passive.OvalAllWindows

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Core Set
variable {Θ : Type} (F : Family) {η : Θ → ℝ} {d k : ℕ} {ε Δ : ℝ}

def cameras (η : Θ → ℝ) (d : ℕ) (θ : Θ) := camera (d+2) (η θ) F.l
def jointRisk (η : Θ → ℝ) (d k : ℕ) (ε : ℝ) :=
  risk 0 (F.cameras η d) F.a F.b ε k

def spread (η : Θ → ℝ) (Δ : ℝ) := Diameter (fun i j => |η i-η j|) Δ

theorem pair_gap (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (p : 0 ≤ ε)
    {r : ℝ} (hr : r ∈ radii 0 (F.cameras η d) F.a F.b ε k)
    {i j : Θ} (g : η i < η j) :
    min (F.b-F.a) ((η j-η i)/9) ≤ 2*r := by
  let w := min (F.b-F.a) ((η j-η i)/9)
  have pw : 0 ≤ w := le_min (sub_nonneg.mpr F.ab.le) (by linarith)
  have qw : w ≤ F.b-F.a := min_le_left ..
  obtain ⟨x,y,v,u,e⟩ := F.interval_pair (a i) (a j) g d pw qw
    (by linarith [show w ≤ (η j-η i)/9 from min_le_right ..])
  obtain ⟨_,A,q⟩ := hr
  have t : F.a+w ∈ Icc F.a F.b := ⟨by linarith,by linarith⟩
  have m := (compressed_iff RealWindow.complete_real _ _ _).mp q _ _ _ _
    (exact_obs p t v i) (exact_obs p (left_mem_Icc.mpr F.ab.le) u j)
    (congrArg (read A) e)
  change w ≤ _
  linarith [m.1]

theorem diameter_gap (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (b : spread η Δ)
    (p : 0 ≤ ε) (d k : ℕ) :
    min (F.b-F.a) (Δ/9)/2 ≤ F.jointRisk η d k ε := by
  apply le_csInf ⟨_,prior F.ab.le⟩
  intro r hr
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm r]
  rcases le_or_gt (F.b-F.a) (2*r) with j|j
  · exact (min_le_left ..).trans j
  apply (min_le_right ..).trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<9)]
  apply b.2
  intro u v
  dsimp only
  have aux {x y : Θ} (l : η x < η y) : η y-η x ≤ 2*r*9 := by
    have z := F.pair_gap a p hr l
    rcases min_le_iff.mp z with s|s <;> linarith
  rcases lt_trichotomy (η u) (η v) with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    linarith [aux h]
  · rw [h,sub_self,abs_zero]
    linarith [hr.1]
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact aux h

theorem saturated (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (b : spread η Δ)
    (p : 0 ≤ ε) (g : 9*(F.b-F.a) ≤ Δ) (d k : ℕ) :
    F.jointRisk η d k ε = (F.b-F.a)/2 := by
  have l := F.diameter_gap a b p d k
  rw [min_eq_left (by linarith : F.b-F.a ≤ Δ/9)] at l
  exact le_antisymm (risk_le (prior F.ab.le)) l

#print axioms pair_gap
#print axioms diameter_gap
#print axioms saturated
end
end Passive.Ellipse.Family
