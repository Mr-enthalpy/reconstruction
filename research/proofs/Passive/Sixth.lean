import Passive.SeparationMoment

namespace Passive.MomentSplit
noncomputable section
open Finset
variable {n : ℕ} {η β e : ℝ} {M G N F : Table} {T S : ℕ → ℝ}

def anchor (M : Table) := M 0 0 - M 1 1
def signal (M : Table) :=
  M 1 1 - M 0 2 - 2*M 2 2 + M 1 3 + M 0 4 - M 1 5 + M 3 3

def Close (n : ℕ) (M N : Table) (e : ℝ) :=
  ∀ i j, i ≤ j → j < n → |M i j - N i j| ≤ e

theorem Split.anchor_eq (h : Split n M G T η) (hn : 2 ≤ n) :
    anchor M = G 0 0 - G 1 1 := by
  unfold anchor
  have a := h.obs 0 0 (by omega)
  have b := h.obs 1 0 (by omega)
  linarith

theorem Split.signal_eq (h : Split n M G T η) (hn : 6 ≤ n) :
    signal M = η*(1-η)*anchor M := by
  have form : signal M = jump M 0 0 - jump M 0 2 - jump M 1 0 := by
    norm_num [signal,jump,diff]
    ring
  have lag : G 1 1 - G 0 2 = η*G 0 0 := by
    simpa [diff] using h.step 0 0 (by omega)
  rw [form,h.j (by omega),h.j (by omega),h.j (by omega),h.anchor_eq (by omega)]
  rw [show G 1 1 = G 0 2 + η*G 0 0 by linarith]
  ring

theorem Close.q (c : Close n M N e) {i r : ℕ} (hn : i+3+r < n) :
    |jump M i r - jump N i r| ≤ 4*e := by
  have a := abs_le.mp (c (i+1) (i+1+r) (by omega) (by omega))
  have b := abs_le.mp (c i (i+2+r) (by omega) (by omega))
  have d := abs_le.mp (c (i+1+1) (i+1+1+r) (by omega) (by omega))
  have g := abs_le.mp (c (i+1) (i+1+2+r) (by omega) (by omega))
  unfold jump diff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Close.five (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (hn : 5 ≤ n) (hb : β ≤ 1/4) :
    |η-β| * (η*(1-η)*G 0 0) ≤ 5*e := by
  have d := c.q (i := 0) (r := 0) (by omega)
  have z := c.q (i := 1) (r := 0) (by omega)
  have b := mul_le_mul_of_nonneg_left d g.lo
  have non := (abs_nonneg _).trans d
  have r := abs_sub (jump M 1 0-jump N 1 0) (β*(jump M 0 0-jump N 0 0))
  rw [abs_mul,abs_of_nonneg g.lo] at r
  have eq : jump M 1 0-jump N 1 0-β*(jump M 0 0-jump N 0 0) =
      (η-β)*(η*(1-η)*G 0 0) := by
    rw [h.ratio hn,g.ratio hn,h.j (by omega)]
    ring
  rw [eq,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg h.lo
    (sub_pos.mpr h.hi).le) h.mass.le)] at r
  linarith [mul_le_mul_of_nonneg_right hb non]

theorem Close.six (c : Close n M N e) (h : Split n M G T η)
    (g : Split n N F S β) (hn : 6 ≤ n) (ha : η ≤ 1/4) (hb : β ≤ 1/4) :
    |η-β| * |anchor M| ≤ 18*e := by
  have b : β*(1-β) ≤ 1/2 := by nlinarith [g.lo]
  have b0 := mul_nonneg g.lo (sub_pos.mpr g.hi).le
  have ax : |anchor M - anchor N| ≤ 2*e := by
    have x := abs_le.mp (c 0 0 le_rfl (by omega))
    have y := abs_le.mp (c 1 1 le_rfl (by omega))
    unfold anchor
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have sig : |signal M - signal N| ≤ 8*e := by
    have u := abs_le.mp (c 1 1 le_rfl (by omega))
    have v := abs_le.mp (c 0 2 (by decide) (by omega))
    have w := abs_le.mp (c 2 2 le_rfl (by omega))
    have x := abs_le.mp (c 1 3 (by decide) (by omega))
    have y := abs_le.mp (c 0 4 (by decide) (by omega))
    have t := abs_le.mp (c 1 5 (by decide) (by omega))
    have z := abs_le.mp (c 3 3 le_rfl (by omega))
    unfold signal
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have eq : signal M-signal N-β*(1-β)*(anchor M-anchor N) =
      (1-η-β)*((η-β)*anchor M) := by
    rw [h.signal_eq hn,g.signal_eq hn]
    ring
  have z := abs_sub (signal M-signal N) (β*(1-β)*(anchor M-anchor N))
  rw [eq,abs_mul,abs_mul (η-β),abs_mul (β*(1-β)),abs_of_nonneg b0,
    abs_of_nonneg (by linarith : 0 ≤ 1-η-β)] at z
  have t := mul_le_mul b ax (abs_nonneg _) (by norm_num)
  have u := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-η-β by linarith)
    (mul_nonneg (abs_nonneg (η-β)) (abs_nonneg (anchor M)))
  linarith

theorem mass_bound {ι : Type} [Fintype ι] (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, |z i| ≤ 1/2) :
    3/4 * mixture η w z 0 0 ≤ mixture η w z 0 0 - mixture η w z 1 1 := by
  unfold mixture
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simp [Boundary.p]
  have u := pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  rw [sq_abs] at u
  linarith [mul_le_mul_of_nonneg_left u (hw i)]

#print axioms Split.signal_eq
#print axioms Close.five
#print axioms Close.six
#print axioms mass_bound
end
end Passive.MomentSplit
