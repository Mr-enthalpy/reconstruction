import Passive.SixSpread

/-! Distance to a single-power fit versus spread around its power. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] {w z x : ι → ℝ} {n : ℕ}
  {M N F : Table} {S : ℕ → ℝ} {v e : ℝ}

theorem Split.zero_tests (h : Split n N F S v) (hn : 6 ≤ n) :
    firstTest N v = 0 ∧ secondTest N v = 0 := by
  constructor
  · rw [firstTest,band_zero,h.signal_eq hn,phi,sub_self]
  · rw [secondTest,h.j (by omega),h.j (by omega),h.j (by omega)]
    ring

theorem Split.zero_certificate (h : Split n N F S v) (hn : 7 ≤ n) :
    certificate N v = 0 := by
  have z : band N 1 = v*band N 0 := by
    unfold band
    simp only [h.j (i := 1) (r := 0) (by omega),h.j (i := 1) (r := 2) (by omega),
      h.j (i := 2) (r := 0) (by omega),h.j (i := 0) (r := 0) (by omega),
      h.j (i := 0) (r := 2) (by omega)]
    ring
  have u := (h.zero_tests (by omega)).1
  unfold firstTest at u
  rw [certificate,z,sub_self,u]
  ring

theorem Close.second_err (c : Close n M N e) (hn : 6 ≤ n) (hv : 0 ≤ v ∧ v ≤ 1/4) :
    |secondTest M v-secondTest N v| ≤ 7*e := by
  have en := c.nonneg (by omega)
  have a := c.q (i := 0) (r := 0) (by omega)
  have b := c.q (i := 1) (r := 0) (by omega)
  have d := c.q (i := 2) (r := 0) (by omega)
  have q : 0 ≤ 2*v := by linarith [hv.1]
  have t : 2*v ≤ 1/2 := by linarith [hv.2]
  have r : v^2 ≤ 1/4 := by nlinarith [hv.1,hv.2]
  rw [show secondTest M v-secondTest N v =
    ((jump M 2 0-jump N 2 0)-2*v*(jump M 1 0-jump N 1 0))+
      v^2*(jump M 0 0-jump N 0 0) by unfold secondTest;ring]
  refine (abs_add_le ..).trans (le_trans (add_le_add (abs_sub ..) le_rfl) ?_)
  rw [abs_mul,abs_mul (v^2),abs_of_nonneg q,abs_of_nonneg (sq_nonneg v)]
  linarith [mul_le_mul t b (abs_nonneg _) (by norm_num),mul_le_mul r a (abs_nonneg _) (by norm_num)]

theorem six_near (h : Ensemble n M w z x) (g : Split n N F S v) (hn : 6 ≤ n)
    (hv : v ≤ 1/4) (c : Close n M N e) :
    spread w x v ≤ 6*√(jump M 0 0 * (7*e)) + 10*e := by
  have u := g.zero_tests hn
  have a : |firstTest M v| ≤ 13*e := by
    have t := c.test_err hn ⟨g.lo,hv⟩
    change |firstTest M v-firstTest N v| ≤ _ at t
    rwa [u.1,sub_zero] at t
  have b := c.second_err hn ⟨g.lo,hv⟩
  rw [u.2,sub_zero] at b
  have p : 0 ≤ jump M 0 0 := by
    rw [h.j (by omega)]
    simp only [pow_zero,one_mul,Boundary.p,mul_one]
    exact sum_nonneg fun i _ => mul_nonneg (h.weight _) (phi_bound (h.power _)).1
  have r := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) p)
  have t := mul_le_mul hv a (abs_nonneg _) (by norm_num)
  have d := mul_le_mul_of_nonneg_left (neg_le_abs (firstTest M v)) g.lo
  linarith [six_spread h hn ⟨g.lo,hv⟩,c.nonneg (by omega)]

theorem seven_near (h : Ensemble n M w z x) (g : Split n N F S v) (hn : 7 ≤ n)
    (hv : v ≤ 1/4) (c : Close n M N e) : 3*spread w x v ≤ 304*e := by
  have b := c.certificate_err hn ⟨g.lo,hv⟩
  rw [g.zero_certificate hn,sub_zero] at b
  linarith [(seven h hn ⟨g.lo,hv⟩).1, le_abs_self (certificate M v)]

#print axioms six_near
#print axioms seven_near
end
end Passive.MomentSplit
