import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interior spectral quantiles from normalized partial sums. Use the
quadratic trial energy directly, without assuming a differentiable limit. -/
namespace Passive.Quantile
noncomputable section
open Filter Finset
open scoped Topology
variable {a D C : ℝ} {x : ℕ → ℕ → ℝ} {n k : ℕ → ℕ} {F : ℝ → ℝ}

def mass (n j : ℕ) : ℝ := (j : ℝ) / n
def energy (x : ℕ → ℝ) (n j : ℕ) : ℝ := (∑ i ∈ range j, x i) / n

theorem support {u : ℕ → ℝ} (mono : Monotone u) (m j l : ℕ) :
    (mass m j - mass m l) * u l ≤ energy u m j - energy u m l := by
  have min : (∑ i ∈ range l, (u i - u l)) ≤ ∑ i ∈ range j, (u i - u l) := by
    rcases le_total j l with h | h
    · rw [← sum_range_add_sum_Ico _ h]
      exact add_le_of_nonpos_right (sum_nonpos fun i hi =>
        sub_nonpos.mpr (mono (mem_Ico.mp hi).2.le))
    · rw [← sum_range_add_sum_Ico _ h]
      exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
        sub_nonneg.mpr (mono (mem_Ico.mp hi).1))
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at min
  unfold mass energy
  rw [← sub_div, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)

def Converges (x : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (F : ℝ → ℝ) :=
  ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
    Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) →
    Tendsto (fun i => energy (x i) (n i) (j i)) atTop (𝓝 (F t))

theorem test (hn : Tendsto n atTop atTop)
    (mono : ∀ i, Monotone (x i)) (lim : Converges x n F)
    (ha : 0 < a) (hb : a < 1)
    (hk : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 a))
    {t r : ℝ} (ht : 0 < t) (ht' : t < 1)
    (gap : F t - F a < (t-a)*r) :
    ∀ᶠ i in atTop, (t-a)*(x i (k i)-r) < 0 := by
  let j := fun i => ⌊t*(n i : ℝ)⌋₊
  have hj : Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have d := hj.sub hk
  have u := ((lim j t ht ht' hj).sub (lim k a ha hb hk)).sub (d.mul_const r)
  have p := (d.mul_const (t-a)).eventually_const_lt
    (mul_self_pos.mpr (show t-a ≠ 0 by intro e;rw [sub_eq_zero.mp e] at gap; simp at gap))
  filter_upwards [p, u.eventually_lt_const (sub_neg.mpr gap)] with i h g
  have y := support (mono i) (n i) (j i) (k i)
  have w : (mass (n i) (j i)-mass (n i) (k i)) * (x i (k i)-r) < 0 := by
    rw [mul_sub]
    exact sub_neg.mpr (y.trans_lt (sub_neg.mp g))
  rcases mul_pos_iff.mp h with ⟨b,f⟩ | ⟨b,f⟩
  · exact mul_neg_of_pos_of_neg f (neg_of_mul_neg_right w b.le)
  · exact mul_neg_of_neg_of_pos f (pos_of_mul_neg_right w b.le)

theorem quantile (hn : Tendsto n atTop atTop)
    (mono : ∀ i, Monotone (x i)) (lim : Converges x n F)
    (ha : 0 < a) (hb : a < 1)
    (hk : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 a))
    (hc : 0 ≤ C)
    (trial : ∀ t : ℝ, 0 < t → t < 1 → F t ≤ F a + D*(t-a) + C*(t-a)^2) :
    Tendsto (fun i => x i (k i)) atTop (𝓝 D) := by
  have small : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < a ∧ h < 1-a ∧ C*h < ε := by
    intro ε pos
    have c : 0 < C+1 := by linarith
    obtain ⟨h, h0, hl⟩ := exists_between (lt_min (lt_min ha (sub_pos.mpr hb)) (div_pos pos c))
    obtain ⟨l,r⟩ := lt_min_iff.mp hl
    exact ⟨h,h0,(lt_min_iff.mp l).1,(lt_min_iff.mp l).2,by linarith [(lt_div_iff₀ c).mp r]⟩
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    obtain ⟨h,h0,l,_u,b⟩ := small (D-r) (sub_pos.mpr hr)
    have L := sub_pos.mpr l
    have U : a-h < 1 := by linarith
    have g : F (a-h)-F a < (a-h-a)*r := by
      nlinarith [trial (a-h) L U,mul_lt_mul_of_pos_right b h0]
    filter_upwards [test hn mono lim ha hb hk L U g] with i hi
    by_contra! he
    exact hi.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr he))
  · intro r hr
    obtain ⟨h,h0,_l,u,b⟩ := small (r-D) (sub_pos.mpr hr)
    have L := add_pos ha h0
    have U : a+h < 1 := by linarith
    have g : F (a+h)-F a < (a+h-a)*r := by
      nlinarith [trial (a+h) L U,mul_lt_mul_of_pos_right b h0]
    filter_upwards [test hn mono lim ha hb hk L U g] with i hi
    by_contra! he
    exact hi.not_ge (mul_nonneg (by linarith) (sub_nonneg.mpr he))

/-- The missing lower tangent follows from the discrete support inequality. -/
theorem tangent (hn : Tendsto n atTop atTop)
    (mono : ∀ i, Monotone (x i)) (lim : Converges x n F)
    (ha : 0 < a) (hb : a < 1)
    (hk : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 a))
    (hc : 0 ≤ C)
    (trial : ∀ t : ℝ, 0 < t → t < 1 → F t ≤ F a + D*(t-a) + C*(t-a)^2) :
    HasDerivAt F D a := by
  have z := quantile hn mono lim ha hb hk hc trial
  have low : ∀ t : ℝ, 0 < t → t < 1 → (t-a)*D ≤ F t-F a := by
    intro t ht hu
    let j := fun i => ⌊t*(n i : ℝ)⌋₊
    have hj : Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hn)
    exact le_of_tendsto_of_tendsto' ((hj.sub hk).mul z)
      ((lim j t ht hu hj).sub (lim k a ha hb hk)) (fun i => support (mono i) _ _ _)
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε he
  have h : Tendsto (fun t : ℝ => a+t) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  have w : Tendsto (fun t : ℝ => C*|t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0)
      from nhdsWithin_le_nhds).abs.const_mul C)
  filter_upwards [h.eventually_const_lt ha,h.eventually_lt_const hb,
    w.eventually_lt_const he, self_mem_nhdsWithin] with t ht hu hw hne
  have ne : t ≠ 0 := hne
  have b := low (a+t) ht hu
  have u := trial (a+t) ht hu
  rw [add_sub_cancel_left] at b u
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, div_sub' ne, abs_div,
    div_lt_iff₀ (abs_pos.mpr ne)]
  rw [abs_of_nonneg (by linarith : 0 ≤ F (a+t)-F a-t*D)]
  have j := mul_lt_mul_of_pos_right hw (abs_pos.mpr ne)
  rw [mul_assoc, ← sq, sq_abs] at j
  linarith

/-- λ i 0 is the largest eigenvalue of the i-th problem.
Extend the row constantly past its final entry. -/
theorem equation7 {L : ℕ → ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (pos : ∀ i j, 0 < L i j) (order : ∀ i, Antitone (L i))
    (six : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (n i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => (∑ l ∈ range (j i), Real.log (L i l)) / (n i : ℝ)^2)
        atTop (𝓝 (-F t)))
    (ha : 0 < a) (hb : a < 1)
    (hk : Tendsto (fun i => mass (n i) (k i)) atTop (𝓝 a))
    (hc : 0 ≤ C)
    (trial : ∀ t : ℝ, 0 < t → t < 1 → F t ≤ F a + D*(t-a) + C*(t-a)^2) :
    HasDerivAt F D a ∧
    Tendsto (fun i => -Real.log (L i (k i)) / (2*(k i : ℝ))) atTop (𝓝 (D/(2*a))) := by
  let X := fun i j => -Real.log (L i j) / (n i : ℝ)
  have mono : ∀ i, Monotone (X i) := by
    intro i j l h
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (pos i l) (order i h))) (Nat.cast_nonneg _)
  have lim : Converges X n F := by
    intro j t ht hu hj
    have g := (six j t ht hu hj).neg
    rw [neg_neg] at g
    refine g.congr' (Eventually.of_forall fun i => ?_)
    unfold energy X
    simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib, sq, mul_inv_rev]
    ring
  refine ⟨tangent hn mono lim ha hb hk hc trial, ?_⟩
  have a' : (2:ℝ)*a ≠ 0 := by positivity
  have z := (quantile hn mono lim ha hb hk hc trial).div (hk.const_mul 2) a'
  refine z.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have u : (n i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply,X,mass]
  rw [← mul_div_assoc,div_div_div_cancel_right₀ u]

/-- A finite version needs just three one-sided energy bounds. -/
theorem three {u : ℕ → ℝ} {m l j k : ℕ} {h ε y : ℝ}
    (mono : Monotone u) (hh : 0 < h)
    (hl : mass m l - mass m k = -h) (hj : mass m j - mass m k = h)
    (base : y - ε ≤ energy u m k)
    (left : energy u m l ≤ y - D*h + C*h^2 + ε)
    (right : energy u m j ≤ y + D*h + C*h^2 + ε) :
    |u k - D| ≤ C*h + 2*ε/h := by
  have L := support mono m l k
  have R := support mono m j k
  rw [hl] at L
  rw [hj] at R
  have eq := div_mul_cancel₀ (2*ε) hh.ne'
  rw [← mul_le_mul_iff_left₀ hh, ← abs_of_pos hh, ← abs_mul, abs_of_pos hh]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms three
#print axioms tangent
#print axioms equation7
#print axioms support
#print axioms quantile
end
end Passive.Quantile
