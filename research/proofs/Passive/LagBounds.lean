import Passive.Sixth

/-! Error transport to all observed lags. Only the last three lags
use propagation, and no lag needs more than two propagation steps. -/
namespace Passive.MomentSplit
noncomputable section
open Finset Boundary
variable {n : ℕ} {η β e : ℝ} {M G N F : Table} {T S : ℕ → ℝ}

theorem ray_bound {z : ℝ} (lo : 0 ≤ η) (hi : η ≤ 1/4)
    (hz : |z| ≤ 1/2) (r : ℕ) : |p η z r| ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [p]
    | 1 => simp [p]
    | j+2 =>
      rw [p]
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg lo]
      linarith [mul_le_mul_of_nonneg_left (ih (j+1) (by omega)) (abs_nonneg z),
        mul_le_mul_of_nonneg_left (ih j (by omega)) lo]

theorem first_row {ι : Type} [Fintype ι] (w z : ι → ℝ)
    (lo : 0 ≤ η) (hi : η ≤ 1/4)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, |z i| ≤ 1/2) (r : ℕ) :
    |mixture η w z 0 r| ≤ mixture η w z 0 0 := by
  simp only [mixture,p,one_mul,mul_one]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) (ray_bound lo hi (hz i) _)

theorem Close.nonneg (c : Close n M N e) (hn : 0 < n) : 0 ≤ e :=
  (abs_nonneg _).trans (c 0 0 le_rfl hn)

theorem short_lag (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (ha : η ≤ 1/4) (hb : β ≤ 1/4)
    (bd : ∀ r, |G 0 r| ≤ G 0 0) {r : ℕ} (b : r+3 < n) :
    β*(1-β)*|T r-S r| ≤ 5*e + |η-β| * G 0 0 := by
  let B := β*(1-β)
  have bn : 0 ≤ B := mul_nonneg g.lo (sub_pos.mpr g.hi).le
  have bu : B ≤ 1 := by unfold B; nlinarith
  have en := c.nonneg (by omega)
  have m := c 0 r (Nat.zero_le _) (by omega)
  have u := h.obs 0 r (by omega)
  have v := g.obs 0 r (by omega)
  rw [zero_add] at u v
  have eq : B*(T r-S r) = B*(M 0 r-N 0 r) - (jump M 0 r-jump N 0 r) +
      ((1-η-β)*(η-β))*G 0 r := by
    rw [u,v,h.j (by omega),g.j (by omega)]
    unfold B
    ring
  have a : |1-η-β| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [h.lo,g.lo]⟩
  change B*|T r-S r| ≤ _
  rw [← abs_of_nonneg bn,← abs_mul,eq]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans ?_) ?_)
  · rw [abs_mul,abs_of_nonneg bn]
    linarith [mul_le_mul bu m (abs_nonneg _) zero_le_one,c.q (i := 0) (r := r) (by omega)]
  · rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) a) (bd r) (abs_nonneg _) (abs_nonneg _)

theorem advance_error (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (bd : ∀ r, |G 0 r| ≤ G 0 0)
    {r : ℕ} (b : r+2 < n) :
    |T (r+2)-S (r+2)| ≤ |T r-S r| + (3*e + |η-β| * G 0 0) := by
  have x := h.obs 0 r (by omega)
  rw [zero_add] at x
  have eq : T (r+2)-S (r+2) = (1-β)*(T r-S r)+
      ((β*(M 0 r-N 0 r)-(diff M 0 r-diff N 0 r))+(η-β)*G 0 r) := by
    rw [h.advance b,g.advance b,x]
    ring
  have a : |diff M 0 r-diff N 0 r| ≤ 2*e := by
    have l := abs_le.mp (c 1 (1+r) (by omega) (by omega))
    have k := abs_le.mp (c 0 (2+r) (by omega) (by omega))
    unfold diff
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [eq]
  refine (abs_add_le ..).trans (add_le_add ?_ ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans ?_) ?_)))
  · rw [abs_mul,abs_of_nonneg (sub_pos.mpr g.hi).le]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [g.lo])
  · rw [abs_mul,abs_of_nonneg g.lo]
    have y := (mul_le_of_le_one_left (abs_nonneg (M 0 r-N 0 r)) g.hi.le).trans
      (c 0 r (Nat.zero_le _) (by omega))
    linarith
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bd r) (abs_nonneg _)

theorem all_lags (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (hn : 5 ≤ n) (ha : η ≤ 1/4) (hb : β ≤ 1/4)
    (bd : ∀ r, |G 0 r| ≤ G 0 0) {r : ℕ} (b : r < n) :
    β*(1-β)*|T r-S r| ≤ 11*e + 3*|η-β| * G 0 0 := by
  have bn := mul_nonneg g.lo (sub_pos.mpr g.hi).le
  have bu : β*(1-β) ≤ 1 := by nlinarith
  have en := c.nonneg (by omega)
  have dn := mul_nonneg (abs_nonneg (η-β)) h.mass.le
  have step (i : ℕ) (bi : i+2 < n) :
      β*(1-β)*|T (i+2)-S (i+2)| ≤ β*(1-β)*|T i-S i| + (3*e+|η-β| * G 0 0) := by
    refine (mul_le_mul_of_nonneg_left (advance_error c h g bd bi) bn).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by linarith) bu)
  by_cases a : r+3 < n
  · linarith [short_lag c h g ha hb bd a]
  obtain ⟨i,rfl⟩ : ∃ i, r = i+2 := ⟨r-2,by omega⟩
  by_cases t : i+3 < n
  · linarith [step i b,short_lag c h g ha hb bd t]
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  linarith [step (j+2) b,step j (by omega),short_lag c h g ha hb bd (r := j) (by omega)]

theorem six_lags (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (hn : 6 ≤ n) (ha : η ≤ 1/4) (hb : β ≤ 1/4)
    (bd : ∀ r, |G 0 r| ≤ G 0 0) (gap : 3/4*G 0 0 ≤ G 0 0-G 1 1)
    {r : ℕ} (b : r < n) : β*(1-β)*|T r-S r| ≤ 83*e := by
  have k := c.six h g hn ha hb
  rw [h.anchor_eq (by omega)] at k
  have l := mul_le_mul_of_nonneg_left (gap.trans (le_abs_self _)) (abs_nonneg (η-β))
  linarith [all_lags c h g (by omega) ha hb bd b]

#print axioms first_row
#print axioms all_lags
#print axioms six_lags
end
end Passive.MomentSplit
