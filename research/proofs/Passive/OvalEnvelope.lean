import Passive.OvalUniform

namespace Passive.Ellipse.Family
noncomputable section
open Real Set
variable (F : Family) {e ε : ℝ} (h : e ∈ Icc (0:ℝ) (1/64)) {d k : ℕ}

def factor := 8/((F.b-F.a)/8)

theorem factor_one : 1 ≤ F.factor := by
  have p := sub_pos.mpr F.ab
  rw [factor,le_div_iff₀ (by positivity)]
  linarith [F.lo,F.hi]

theorem fit (d k : ℕ) (p : 0 ≤ ε) :
    let S := min (F.b-F.a) ((F.segment h).normalWidth k (d+2)+ε)
    S ≤ F.factor*F.reading e d k ε ∧ F.reading e d k ε ≤ F.factor*S := by
  have g := F.finite h d k p
  have a := sub_pos.mpr F.ab
  have b : 0 ≤ (F.segment h).normalWidth k (d+2) :=
    le_csInf ⟨1,Leak.feasible _ _⟩ fun _ z => z.1
  dsimp only at g ⊢
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),div_mul_eq_mul_div]
  have q : 0 ≤ min (F.b-F.a) ((F.segment h).normalWidth k (d+2)+ε) := by positivity
  exact ⟨by linarith [mul_nonneg a.le q,g.1],by simpa only [show (4:ℝ)*2=8 by norm_num] using g.2⟩

def bound := 2*F.factor*F.factor

theorem bound_one : 1 ≤ F.bound := by
  unfold bound
  nlinarith [F.factor_one]

include h in
theorem envelope (hd : k < d+2) (p : 0 ≤ ε) :
    let W := max (F.reading e d k 0) (min 1 ε)
    W ≤ F.bound*F.reading e d k ε ∧ F.reading e d k ε ≤ F.bound*W := by
  let b := F.b-F.a
  let x := (F.segment h).normalWidth k (d+2)
  let D := F.factor
  let W := max (F.reading e d k 0) (min 1 ε)
  have a := F.fit h d k p
  have z := F.fit h d k (ε := 0) le_rfl
  simp only [add_zero] at z
  have ab : 0 < b := sub_pos.mpr F.ab
  have db : 1 ≤ D*b := by
    change 1 ≤ 8/(b/8)*b
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have dx : 0 < x := (F.segment h).normal_pos hd
  have j : 1 ≤ D := F.factor_one
  have dj : 0 < D := zero_lt_one.trans_le j
  have s : min b x ≤ min b (x+ε) := min_le_min_left _ (le_add_of_nonneg_right p)
  have t : min 1 ε ≤ D*min b (x+ε) := by
    rw [mul_min_of_nonneg _ _ dj.le]
    exact le_min ((min_le_left ..).trans db) ((min_le_right ..).trans
      ((le_add_of_nonneg_left dx.le).trans (le_mul_of_one_le_left (by positivity) j)))
  have u : min b (x+ε) ≤ min b x + min 1 ε := by
    have b1 : b ≤ 1 := by unfold b; linarith [F.lo,F.hi]
    rcases le_total b x with l|l
    · rw [min_eq_left l]
      exact (min_le_left ..).trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right l]
      rcases le_total 1 ε with r|r
      · rw [min_eq_left r]
        exact (min_le_left ..).trans (by linarith)
      · rw [min_eq_right r]
        exact min_le_right ..
  have pw := F.reading_pos h hd p
  have pw' : 0 ≤ W := (F.reading_pos h hd le_rfl).le.trans (le_max_left ..)
  constructor
  · have r : W ≤ D*min b (x+ε) := max_le
      (z.2.trans (mul_le_mul_of_nonneg_left s dj.le)) t
    refine (r.trans (mul_le_mul_of_nonneg_left a.1 dj.le)).trans ?_
    change D*(D*_) ≤ 2*D*D*_
    linarith [mul_nonneg (sq_nonneg D) pw.le]
  · have r : min b x ≤ D*W := z.1.trans (mul_le_mul_of_nonneg_left (le_max_left ..) dj.le)
    have v : min 1 ε ≤ D*W := (le_max_right ..).trans (le_mul_of_one_le_left pw' j)
    refine a.2.trans ((mul_le_mul_of_nonneg_left (u.trans (add_le_add r v)) dj.le).trans ?_)
    change D*(D*W+D*W) ≤ 2*D*D*W
    exact le_of_eq (by ring)

#print axioms bound_one
#print axioms envelope
end
end Passive.Ellipse.Family
