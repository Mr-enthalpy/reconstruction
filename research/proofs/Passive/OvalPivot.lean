import Passive.OvalBoundary

namespace Passive.Ellipse.Family
noncomputable section
open Threshold Set
variable (F : Family) {e x : ℝ}

def pivot (e : ℝ) := F.star-e*F.G/F.K

theorem beta_id : (F.b-F.a)*F.beta = F.g := by
  unfold beta g secondChange W fifth cubic
  ring

theorem alpha_id : F.alpha = (1+F.a*F.b)*(F.l-F.star) := by
  have m : 0 < 1+F.a*F.b := by nlinarith [F.lo,F.ab]
  rw [alpha,star,critical,mul_sub,mul_div_cancel₀ _ m.ne']
  ring

theorem pivot_id (e : ℝ) :
    (1+F.a*F.b)*(F.star-F.pivot e) = e*(F.tune F.star).beta := by
  have j := (F.tune F.star).beta_id
  rw [F.tuned_g] at j
  have l := sub_pos.mpr F.ab
  apply mul_left_cancel₀ l.ne'
  rw [pivot,sub_sub_cancel,← mul_assoc,← K,mul_div_cancel₀ _ F.gain.ne',
    mul_left_comm (F.b-F.a) e]
  exact congrArg (e * ·) j.symm

theorem pivot_distance (h : e ∈ Icc (0:ℝ) (1/64)) :
    |F.star-F.pivot e| ≤ 2307*e := by
  obtain ⟨d,_,m⟩ := (F.tune F.star).rel_exp h
  have u : |(F.tune F.star).beta| ≤ 2307 := by
    linarith [abs_nonneg (F.tune F.star).alpha,abs_nonneg d,abs_nonneg (0:ℝ)]
  have a := mul_nonneg F.lo (F.lo.trans F.ab.le)
  have j := congrArg (fun t : ℝ => |t|) (F.pivot_id e)
  dsimp only at j
  rw [abs_mul,abs_of_pos (by linarith : 0 < 1+F.a*F.b),abs_mul,abs_of_nonneg h.1] at j
  linarith [mul_le_mul_of_nonneg_left u h.1,mul_nonneg a (abs_nonneg (F.star-F.pivot e))]

theorem radial_factor (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ u : ℝ, |u| ≤ 1 ∧ (F.tune x).beta-(F.tune F.star).beta = (x-F.star)*u := by
  let a := F.a
  let b := F.b
  let u := -3*(a^2+a*b+b^2)+a*b*(x+F.star+3*a*b-a^2-b^2)
  have lo : 0 ≤ a := F.lo
  have hi : b ≤ 1/4 := F.hi
  have ab : a < b := F.ab
  have z := mul_nonneg lo (lo.trans ab.le)
  have k : a*b ≤ 1/16 := by nlinarith
  have t : -1 ≤ x+F.star+3*a*b-a^2-b^2 ∧ x+F.star+3*a*b-a^2-b^2 ≤ 3 := by
    constructor <;> nlinarith [hx.1,hx.2,F.star_range.1,F.star_range.2]
  refine ⟨u,?_,?_⟩
  · unfold u
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left t.1 z,mul_le_mul_of_nonneg_left t.2 z]
  rw [beta,beta,F.tuned hx,F.tuned F.star_mem]
  simp only [tune]
  unfold W cubic speed u a b
  ring

theorem pivot_error (h : e ∈ Icc (0:ℝ) (1/64)) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ M : ℝ, 63/64 ≤ M ∧
      |(F.tune x).alpha+e*(F.tune x).beta-M*(x-F.pivot e)| ≤ 2307*e^2 := by
  obtain ⟨u,l,eq⟩ := F.radial_factor hx
  let M := 1+F.a*F.b+e*u
  have j := mul_le_mul_of_nonneg_left (abs_le.mp l).1 h.1
  refine ⟨M,by unfold M; linarith [h.2,mul_nonneg F.lo (F.lo.trans F.ab.le)],?_⟩
  have k : (F.tune x).alpha = (1+F.a*F.b)*(x-F.star) := by
    rw [alpha_id,F.tuned hx]; rfl
  rw [k,show (1+F.a*F.b)*(x-F.star)+e*(F.tune x).beta-M*(x-F.pivot e) =
    -(e*u*(F.star-F.pivot e)) by
      unfold M; linarith [F.pivot_id e,congrArg (e * ·) eq],abs_neg,abs_mul,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_mul (mul_le_of_le_one_right h.1 l) (F.pivot_distance h)
    (abs_nonneg _) h.1).trans_eq (by ring)

theorem uniform_sign (p : 0 < e) (q : e ≤ 1/64) (hx : x ∈ Icc (0:ℝ) 1) :
    (F.pivot e + 12200*e^2 < x → F.curve e x < 0) ∧
    (x < F.pivot e - 12200*e^2 → 0 < F.curve e x) := by
  have h : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,q⟩
  obtain ⟨M,l,j⟩ := F.pivot_error h hx
  have t := (F.tune x).sign_test h p
  rw [show (F.tune x).value 0 = F.value 0 by rw [zero,zero]; rfl] at t
  have m := mul_le_mul_of_nonneg_right l (sq_nonneg e)
  have n : 0 < M := by linarith
  rw [abs_le] at j
  constructor
  · intro a
    exact sub_neg.mpr (t.1 (by linarith [mul_lt_mul_of_pos_left a n,sq_nonneg e]))
  · intro a
    exact sub_pos.mpr (t.2 (by linarith [mul_lt_mul_of_pos_left a n,sq_nonneg e]))

theorem uniform_root (p : 0 < e) (q : e ≤ 1/64) (r : F.Root e x) :
    |x-F.pivot e| ≤ 12200*e^2 := by
  obtain ⟨l,u⟩ := F.uniform_sign p q r.1
  rw [abs_le]
  constructor
  · by_contra! h
    linarith [u (by linarith),r.2]
  · by_contra! h
    linarith [l (by linarith),r.2]

#print axioms uniform_root
#print axioms uniform_sign
#print axioms pivot_error
end
end Passive.Ellipse.Family
