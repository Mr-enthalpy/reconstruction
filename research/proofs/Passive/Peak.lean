import Passive.ArcBound

namespace Passive.Arc
noncomputable section
open MeasureTheory Real Finset Sensor Principal Quantile Filter
variable {n d j : ℕ} {a b : ℝ}

def peak (a b : ℝ) (n j : ℕ) :=
  ⨆ t : Fin n → ℝ, pairs (fun i =>
    (if i ∈ initial n j then segment a b else unitCircle) (t i))

theorem ratio_pos (ab : a < b) (hj : j ≤ d+2) : 0 < ratioInt a b (d+2) j := by
  have h := (bounds (row_pos d ab 0) (sorted d ab 0) hj).1
  rw [← coefficients,equation8 ab j hj] at h
  exact pos_of_mul_pos_right ((prod_pos fun i _ => row_pos d ab 0 i).trans_le h)
    (Nat.cast_nonneg _)

theorem peak_compare (ab : a < b) (hj : j ≤ d+2) :
    0 < ratioInt a b (d+2) j ∧
    ratioInt a b (d+2) j ≤ peak a b (d+2) j ∧
    peak a b (d+2) j ≤ ((d+2).factorial : ℝ) *
      (2*((d+2:ℕ):ℝ))^(d+2) * ((d+2).factorial * ratioInt a b (d+2) j) := by
  let S := initial (d+2) j
  let f := fun t : Fin (d+2) → ℝ =>
    pairs (fun i => (if i ∈ S then segment a b else unitCircle) (t i))
  have ub : BddAbove (Set.range f) :=
    ⟨_, Set.forall_mem_range.mpr (peak_bound ab S)⟩
  have lo : mixed law (segment a b) unitCircle S ≤ peak a b (d+2) j := by
    have hn (t) : 0 ≤ f t := prod_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
    have m := integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin (d+2) => law))
      (f := f) (Eventually.of_forall hn) (integrable_const (peak a b (d+2) j))
      (Eventually.of_forall (fun t => le_ciSup ub t))
    simpa [integral_const,measureReal_def] using m
  have eq : mixed law (segment a b) unitCircle S =
      (d+2).factorial * ratioInt a b (d+2) j := by
    rw [ratioInt,empty_value,mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos (d+2)).ne')]
  have p := ratio_pos ab hj
  refine ⟨p,?_,?_⟩
  · rw [eq] at lo
    exact (le_mul_of_one_le_left p.le
      (by exact_mod_cast Nat.factorial_pos (d+2))).trans lo
  · rw [← eq]
    exact ciSup_le (peak_bound ab S)

theorem log_peak {n : ℕ} {P R : ℝ} (hn : 0 < n) (hr : 0 < R) (lo : R ≤ P)
    (hi : P ≤ (n.factorial:ℝ) * (2*(n:ℝ))^n * (n.factorial * R)) :
    0 ≤ log P - log R ∧ log P - log R ≤ (n:ℝ)*(log 2 + 3*log n) := by
  have h : 0 < (n:ℝ) := by positivity
  have fac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have f := log_le_log fac (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at f
  have u := log_le_log (hr.trans_le lo) hi
  rw [log_mul (by positivity) (by positivity),log_mul fac.ne' (by positivity),
    log_pow,log_mul (by norm_num) h.ne',log_mul fac.ne' hr.ne'] at u
  exact ⟨sub_nonneg.mpr (log_le_log hr lo),by linarith⟩

#print axioms peak_compare
#print axioms log_peak
end
end Passive.Arc
