import Passive.OvalTail

namespace Passive.Oval
noncomputable section
open Sensor Real Principal Arc Cosine
variable {e a b : ℝ} {n m k d D : ℕ}

private theorem scalar {v w q L T : ℝ} (pl : 0 < L) (h : |v-w| ≤ T*q) :
    L*(v*v) ≤ (L+T^2)*(w*w+L*q^2) := by
  have u : |v| ≤ |w|+T*q := by
    simpa only [sub_add_cancel,add_comm (T*q)] using
      (abs_add_le (v-w) w).trans (add_le_add_right h |w|)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) u 2) pl.le
  rw [sq_abs] at z
  have eq : (L+T^2)*(w*w+L*q^2) = L*(|w|+T*q)^2 + (T*|w|-L*q)^2 := by
    conv_lhs => rw [← sq,← sq_abs w]
    ring
  rw [eq,← sq]
  exact z.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem eigen_mono (ab : a < b) (e : ℝ) (hk : k < n) (hj : k < n+m) :
    (model n ab e).eigen hk ≤ (model (n+m) ab e).eigen hj := by
  let A := model n ab e
  let B := model (n+m) ab e
  let C := columns (axes (symmetric B.cont)) hj.le
  obtain ⟨p,ne,z,l⟩ := missed (symmetric A.cont) hk ((headMap n m).comp C)
  have hz : read C (appendMap n m p) = 0 := by
    apply (read_zero _ _).mpr
    intro u
    rw [real_inner_comm,adj,real_inner_comm]
    exact (read_zero _ _).mp z u
  have h := upper (symmetric B.cont) hj _ hz
  rw [append_norm,Arc.test] at h
  rw [Arc.test] at l
  have eq (θ : ℝ) : inner ℝ (B.P (sample B.ab θ)) (appendMap n m p) =
      inner ℝ (A.P (sample A.ab θ)) p := inner_prefix p m e _
  simp_rw [eq] at h
  exact le_of_mul_le_mul_right (l.trans h) (pow_pos (norm_pos_iff.mpr ne) 2)

theorem eigen_tail (I : Ellipse.Segment e) (hk : k < n) (hj : k < n+m)
    (pl : 0 < (model n I.ab e).eigen hk) :
    (model (n+m) I.ab e).eigen hj ≤ (model n I.ab e).eigen hk + (4*(1/2:ℝ)^n)^2 := by
  let A := model n I.ab e
  let B := model (n+m) I.ab e
  let C := columns (axes (symmetric A.cont)) hk.le
  let L := A.eigen hk
  let T := 4*(1/2:ℝ)^n
  obtain ⟨p,ne,z,l⟩ := missed (symmetric B.cont) hj ((appendMap n m).comp C)
  let r := headMap n m p
  let q := ‖p - appendMap n m r‖
  have hz : read C r = 0 := by
    apply (read_zero _ _).mpr
    intro u
    rw [show r = headMap n m p from rfl,← adj]
    exact (read_zero _ _).mp z u
  have h := upper (symmetric A.cont) hk r hz
  rw [Arc.test] at h l
  let v := fun θ => inner ℝ (B.P (sample B.ab θ)) p
  let w := fun θ => inner ℝ (A.P (sample A.ab θ)) r
  have cv : Continuous v := (B.series p).cont
  have cw : Continuous w := (A.series r).cont
  have pp : 0 < L := pl
  have j : avg (fun θ => L*(v θ*v θ)) ≤
      avg (fun θ => (L+T^2)*(w θ*w θ+L*q^2)) := by
    apply avg_le (continuous_const.mul (cv.mul cv))
      (continuous_const.mul ((cw.mul cw).add continuous_const))
    intro θ
    exact scalar pl (rem_bound (I.range (inside I.ab θ)) p)
  rw [avg_mul,avg_mul,avg_add (cw.mul cw) continuous_const,avg_const] at j
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr ne) 2)
  apply le_of_mul_le_mul_left _ pp
  refine ((mul_le_mul_of_nonneg_left l pp.le).trans j).trans ?_
  have eq : q^2+‖r‖^2 = ‖p‖^2 := split_norm p
  change _ ≤ L*((L+T^2)*‖p‖^2)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right h (L*q^2))
    (show 0 ≤ L+T^2 by positivity)).trans ?_
  change (L+T^2)*(L*‖r‖^2+L*q^2) ≤ _
  rw [← eq]
  exact le_of_eq (by ring)

theorem at_index (hk : k < d+2) (ab : a < b) (e : ℝ) :
    spectrum d ab e k = (model (d+2) ab e).eigen hk := by
  unfold spectrum Model.eigen
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ hk))

theorem increment (I : Ellipse.Segment e) (hk : k < d+2) (hd : d+2 ≤ D+2) :
    spectrum d I.ab e k ≤ spectrum D I.ab e k ∧
    spectrum D I.ab e k ≤ spectrum d I.ab e k + (4*(1/2:ℝ)^(d+2))^2 := by
  have p := pos_spectrum d I.ab e k
  rw [at_index hk] at p
  rw [at_index hk,at_index (hk.trans_le hd)]
  suffices ∀ N, ∀ hj : k < N, d+2 ≤ N →
      (model (d+2) I.ab e).eigen hk ≤ (model N I.ab e).eigen hj ∧
      (model N I.ab e).eigen hj ≤ (model (d+2) I.ab e).eigen hk + (4*(1/2:ℝ)^(d+2))^2 from
    this _ _ hd
  intro N hj h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨eigen_mono I.ab e hk hj,eigen_tail I hk hj p⟩

#print axioms eigen_mono
#print axioms eigen_tail
#print axioms increment
end
end Passive.Oval
