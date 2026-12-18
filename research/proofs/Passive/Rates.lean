import Passive.Joint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Root rates admit exactly zero noise, including infinitely many zero
terms. A constant prefactor can be lost on either side. -/
namespace Passive.Rates
noncomputable section
open Filter Real
open scoped Topology
variable {k : ℕ → ℕ} {A B J : ℕ → ℝ} {a b q r : ℝ}

def Rate (k : ℕ → ℕ) (A : ℕ → ℝ) (q : ℝ) :=
  Tendsto (fun i => (A i) ^ (k i : ℝ)⁻¹) atTop (𝓝 q)

theorem constant (hk : Tendsto k atTop atTop) (ha : 0 < a) :
    Rate k (fun _ => a) 1 := by
  have h : Tendsto (fun i => (k i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
  have t := (Real.continuous_exp.tendsto _).comp (h.const_mul (log a))
  simpa [Rate,rpow_def_of_pos ha,Function.comp_def] using t

theorem product (h : Rate k A q) (g : Rate k B r)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    Rate k (fun i => A i*B i) (q*r) := by
  exact (Tendsto.mul h g).congr' (Eventually.of_forall fun i =>
    (mul_rpow (ha i) (hb i)).symm)

theorem squeeze (h : Rate k A q) (g : Rate k B q) (ha : ∀ i, 0 ≤ A i)
    (bounds : ∀ i, A i ≤ J i ∧ J i ≤ B i) : Rate k J q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h g ?_ ?_
  · exact fun i => rpow_le_rpow (ha i) (bounds i).1 (by positivity)
  · exact fun i => rpow_le_rpow ((ha i).trans (bounds i).1) (bounds i).2 (by positivity)

theorem addition (hk : Tendsto k atTop atTop)
    (h : Rate k A q) (g : Rate k B r)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    Rate k (fun i => A i+B i) (max q r) := by
  have m : Rate k (fun i => max (A i) (B i)) (max q r) :=
    (Tendsto.max h g).congr' (Eventually.of_forall fun i =>
      (rpow_max (ha i) (hb i) (inv_nonneg.mpr (Nat.cast_nonneg (k i)))).symm)
  have n : ∀ i, 0 ≤ max (A i) (B i) := fun i => (ha i).trans (le_max_left ..)
  have u := product (constant hk (by norm_num : (0:ℝ) < 2)) m
    (fun _ => by norm_num) n
  rw [one_mul] at u
  apply squeeze m u n
  intro i
  exact ⟨max_le (by linarith [hb i]) (by linarith [ha i]),
    by linarith [le_max_left (A i) (B i),le_max_right (A i) (B i)]⟩

theorem clip (hk : Tendsto k atTop atTop) (h : Rate k A q)
    (ha : ∀ i, 0 ≤ A i) (hb : 0 < b) :
    Rate k (fun i => min b (A i)) (min 1 q) := by
  refine (Tendsto.min (constant hk hb) h).congr' (Eventually.of_forall fun i => ?_)
  have hp : 0 ≤ (k i : ℝ)⁻¹ := by positivity
  dsimp only
  rcases le_total b (A i) with t|t
  · rw [min_eq_left t,min_eq_left (rpow_le_rpow hb.le t hp)]
  · rw [min_eq_right t,min_eq_right (rpow_le_rpow (ha i) t hp)]

theorem compare (hk : Tendsto k atTop atTop) (h : Rate k A q) (hn : ∀ i, 0 ≤ A i)
    (ha : 0 < a) (hb : 0 < b)
    (bounds : ∀ i, a*A i ≤ J i ∧ J i ≤ b*A i) : Rate k J q := by
  have l := product (constant hk ha) h (fun _ => ha.le) hn
  have u := product (constant hk hb) h (fun _ => hb.le) hn
  rw [one_mul] at l u
  exact squeeze l u (fun i => mul_nonneg ha.le (hn i)) bounds

theorem noise {γ : ℝ} (pos : ∀ i, 0 < A i)
    (h : Tendsto (fun i => -log (A i)/(k i : ℝ)) atTop (𝓝 γ)) :
    Rate k A (exp (-γ)) := by
  refine ((Real.continuous_exp.tendsto _).comp h.neg).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply]
  rw [rpow_def_of_pos (pos i)]
  simp [div_eq_mul_inv]

theorem logarithm (h : Rate k A (exp (-q))) (pos : ∀ i, 0 < A i) :
    Tendsto (fun i => -log (A i)/(k i : ℝ)) atTop (𝓝 q) := by
  have z := (Tendsto.log h (exp_pos _).ne').neg
  rw [log_exp,neg_neg] at z
  refine z.congr' (Eventually.of_forall fun i => ?_)
  simp only [log_rpow (pos i),div_eq_mul_inv]
  ring

theorem index (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) :
    Rate k (fun i => (k i : ℝ)) 1 := by
  have h : Tendsto (fun i => log (k i : ℝ)/(k i : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp hk)
  have z := (Real.continuous_exp.tendsto _).comp h
  rw [exp_zero] at z
  refine z.congr' (Eventually.of_forall fun i => ?_)
  have p : (0:ℝ) < k i := by exact_mod_cast hp i
  simp [rpow_def_of_pos p,div_eq_mul_inv]

/-- The upper comparison may lose a whole factor k, enough for (4)
when n/k is bounded. L indexes the single eigenvalue λ_(k+1). -/
theorem spectrum {L : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hl : ∀ i, 0 < L i)
    (lim : Tendsto (fun i => -log (L i)/(2*(k i : ℝ))) atTop (𝓝 q))
    (ha : 0 < a) (hb : 0 < b)
    (bounds : ∀ i, a*√(L i) ≤ J i ∧ J i ≤ b*((k i : ℝ)*√(L i))) :
    Rate k J (exp (-q)) := by
  have h : Rate k (fun i => √(L i)) (exp (-q)) := by
    apply noise (fun i => sqrt_pos.mpr (hl i))
    refine lim.congr' (Eventually.of_forall fun i => ?_)
    simp only [log_sqrt (hl i).le]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have u := product (index hk hp) h (fun i => Nat.cast_nonneg _) (fun _ => sqrt_nonneg _)
  have l := product (constant hk ha) h (fun _ => ha.le) (fun _ => sqrt_nonneg _)
  have v := product (constant hk hb) u (fun _ => hb.le)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))
  rw [one_mul] at l
  rw [one_mul,one_mul] at v
  exact squeeze l v (fun i => mul_nonneg ha.le (sqrt_nonneg _)) bounds

open Core Sensor Kernel Leak
theorem fixed_rate {d n : ℕ → ℕ} {τ L : ℝ} {o : ∀ i, Fin (d i)}
    {K : ∀ i, Camera (d i) (n i)} {N : ∀ i, Ratios a b → Space (n i)}
    (hk : Tendsto k atTop atTop) (hab : a < b) (short : b-a ≤ 1)
    (reg : ∀ i, Regular (o i) (K i) (N i) τ L)
    (h : Rate k (fun i => width (k i) (curve (N i))) q)
    (g : Rate k B r) (hb : ∀ i, 0 ≤ B i) :
    Rate k (fun i => risk (o i) (fun _ : Unit => K i) a b (B i) (k i))
      (min 1 (max q r)) := by
  have hw : ∀ i, 0 ≤ width (k i) (curve (N i)) :=
    fun i => le_csInf ⟨1,feasible _ _⟩ fun _ p => p.1
  have t := clip hk (addition hk h g hw hb) (fun i => add_nonneg (hw i) (hb i))
    (sub_pos.mpr hab)
  have ht := (reg 0).scale
  have hl := (reg 0).pos
  apply compare hk t (fun i => le_min (sub_nonneg.mpr hab.le) (add_nonneg (hw i) (hb i)))
    (show 0 < τ/6 by positivity) (show 0 < 4*L/τ by positivity)
  intro i
  simpa only [div_mul_eq_mul_div] using fixed (k := k i) (K i) (reg i) (hb i) short

theorem clipped_exponent {γ : ℝ} (h : Rate k A (min 1 (max (exp (-q)) (exp (-γ)))))
    (pos : ∀ i, 0 < A i) (hq : 0 ≤ q) (hg : 0 ≤ γ) :
    Tendsto (fun i => -log (A i)/(k i : ℝ)) atTop (𝓝 (min q γ)) := by
  apply logarithm _ pos
  rw [min_eq_right (max_le (exp_le_one_iff.mpr (neg_nonpos.mpr hq))
    (exp_le_one_iff.mpr (neg_nonpos.mpr hg)))] at h
  rcases le_total q γ with l|l
  · rw [min_eq_left l]
    rwa [max_eq_left (exp_le_exp.mpr (neg_le_neg l))] at h
  · rw [min_eq_right l]
    rwa [max_eq_right (exp_le_exp.mpr (neg_le_neg l))] at h

#print axioms clipped_exponent
#print axioms spectrum
#print axioms addition
#print axioms noise
#print axioms fixed_rate
end
end Passive.Rates
