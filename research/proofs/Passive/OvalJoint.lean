import Passive.OvalDeviation

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Real Set
variable {Θ : Type} (F : Family) {η : Θ → ℝ} {d k : ℕ} {ε Δ : ℝ}

def diameter (η : Θ → ℝ) := sSup {x | ∃ i j, x = |η i-η j|}

theorem diameter_spec (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (θ : Θ) :
    spread η (diameter η) := by
  let s := {x | ∃ i j, x = |η i-η j|}
  have m : BddAbove s := by
    refine ⟨1/64,?_⟩
    rintro x ⟨i,j,rfl⟩
    rw [abs_le]
    constructor <;> linarith [(a i).1,(a i).2,(a j).1,(a j).2]
  refine ⟨fun i j => le_csSup m ⟨i,j,rfl⟩,?_⟩
  intro c b
  refine csSup_le (s := s) ⟨_,θ,θ,rfl⟩ ?_
  rintro x ⟨i,j,rfl⟩
  exact b i j

theorem spread_cost (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (b : spread η Δ)
    (p : 0 ≤ ε) (d k : ℕ) : min 1 Δ ≤ F.bound*F.jointRisk η d k ε := by
  have j := F.diameter_gap a b p d k
  have q := sub_pos.mpr F.ab
  have u : 18 ≤ F.factor := by
    rw [factor,le_div_iff₀ (by positivity)]
    linarith [F.lo,F.hi]
  have v : F.factor ≤ F.bound := by unfold bound; nlinarith
  rcases le_total (F.b-F.a) (Δ/9) with l|l
  · rw [min_eq_left l] at j
    refine (min_le_left ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right v
      (show 0 ≤ F.jointRisk η d k ε by linarith)))
    rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  · rw [min_eq_right l] at j
    rcases le_total Δ 0 with g|g
    · have nn : 0 ≤ F.jointRisk η d k ε := le_csInf ⟨_,prior F.ab.le⟩ fun _ h => h.1
      exact (min_le_right ..).trans (g.trans (mul_nonneg (by linarith) nn))
    exact (min_le_right ..).trans ((show Δ ≤ 18*F.jointRisk η d k ε by linarith).trans
      (mul_le_mul_of_nonneg_right (u.trans v) (by linarith)))

theorem joint_bound (a : ∀ i, η i ∈ Icc (0:ℝ) (1/64)) (b : spread η Δ)
    (θ : Θ) (hd : k < d+4) (p : 0 ≤ ε) :
    let W := max (F.reading (η θ) (d+2) k 0) (min 1 (ε+Δ))
    W ≤ 6*F.bound*F.jointRisk η d k ε ∧ F.jointRisk η d k ε ≤ 6*F.bound*W := by
  let W := max (F.reading (η θ) (d+2) k 0) (min 1 (ε+Δ))
  have dp : 0 ≤ Δ := (abs_nonneg _).trans (b.1 θ θ)
  have q : 0 < F.bound := zero_lt_one.trans_le F.bound_one
  have s := F.sandwich a b θ d k ε
  have m := F.envelope (a θ) (d := d+2) hd p
  have l := m.1.trans (mul_le_mul_of_nonneg_left s.1 q.le)
  have z := F.spread_cost a b p d k
  have w : 0 < F.reading (η θ) (d+2) k 0 := F.reading_pos (a θ) (d := d+2) hd le_rfl
  have j := (le_max_left ..).trans l
  have nn := w.trans_le j
  constructor
  · refine max_le (by linarith) ?_
    have y := (le_max_right ..).trans l
    by_cases u : ε ≤ 1
    · rw [min_eq_right u] at y
      by_cases v : Δ ≤ 1
      · rw [min_eq_right v] at z
        exact (min_le_right ..).trans (by linarith)
      · rw [min_eq_left (le_of_not_ge v)] at z
        exact (min_le_left ..).trans (by linarith)
    · rw [min_eq_left (le_of_not_ge u)] at y
      exact (min_le_left ..).trans (by linarith)
  · have r := F.envelope (a θ) (d := d+2) hd (by positivity : 0 ≤ ε+6*Δ)
    have l0 : F.reading (η θ) (d+2) k 0 ≤ W := le_max_left ..
    have l1 : min 1 (ε+Δ) ≤ W := le_max_right ..
    have v : min 1 (ε+6*Δ) ≤ 6*W := by
      rcases le_total 1 (ε+Δ) with g|g
      · rw [min_eq_left g] at l1
        exact (min_le_left ..).trans (by linarith)
      · rw [min_eq_right g] at l1
        exact (min_le_right ..).trans (by linarith)
    refine (s.2.trans r.2).trans ?_
    rw [mul_comm 6 F.bound,mul_assoc F.bound 6]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith : F.reading (η θ) (d+2) k 0 ≤ 6*W) v) q.le

#print axioms diameter_spec
#print axioms spread_cost
#print axioms joint_bound
end
end Passive.Ellipse.Family
