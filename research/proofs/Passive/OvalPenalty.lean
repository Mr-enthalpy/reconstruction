import Passive.OvalReading

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real
variable (F : Family) {e γ : ℝ} {k d : ℕ → ℕ} {ε : ℕ → ℝ}

def penalty (e : ℝ) (d k : ℕ) (ε : ℝ) :=
  log (F.reading e d k ε / F.reading 0 d k ε) / (k:ℝ)

private theorem base : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/64) := by constructor <;> norm_num

theorem penalty_limit (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k) :
    Tendsto (fun i => F.penalty e (d i) (k i) 0) atTop (𝓝 (F.value 0-F.value e)) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.penalty e (d i) (k i) (ε i)) atTop
        (𝓝 (min (F.value 0) γ - min (F.value e) γ))) := by
  have a := F.plateau_index base hk hp hd j
  have b := F.plateau_index h hk hp hd j
  have eq (i : ℕ) (x : ℝ) (p : 0 ≤ x) :
      F.index 0 (d i) (k i) x - F.index e (d i) (k i) x = F.penalty e (d i) (k i) x := by
    rw [index,index,penalty,log_div (F.reading_pos h (hd i) p).ne'
      (F.reading_pos base (hd i) p).ne']
    ring
  refine ⟨(a.1.sub b.1).congr' (Eventually.of_forall fun i => eq i 0 le_rfl),?_⟩
  intro u p g hg z
  exact ((a.2 u p g hg z).sub (b.2 u p g hg z)).congr'
    (Eventually.of_forall fun i => eq i _ (p i).le)

theorem critical_penalty (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (c : F.l = Threshold.critical F.a F.b) (small : 12000*e ≤ F.g)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k) :
    let D := F.value 0-F.value e
    e^2*F.g/2 ≤ D ∧ D ≤ (18000/(F.b-F.a))*e^2 ∧
    Tendsto (fun i => F.penalty e (d i) (k i) 0) atTop (𝓝 D) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.penalty e (d i) (k i) (ε i)) atTop
        (𝓝 (min D (max 0 (γ-F.value e))))) := by
  obtain ⟨p,l,u⟩ := F.critical_order h c small
  obtain ⟨a,b⟩ := F.penalty_limit h hk hp hd j
  refine ⟨l,u,a,?_⟩
  intro v hv g hg z
  have eq : min (F.value 0) g - min (F.value e) g =
      min (F.value 0-F.value e) (max 0 (g-F.value e)) := by
    have r : 0 ≤ F.value 0-F.value e := (by positivity : 0 ≤ e^2*F.g/2).trans l
    rcases le_total g (F.value e) with w|w
    · rw [min_eq_right (show g ≤ F.value 0 by linarith),min_eq_right w,
        max_eq_left (sub_nonpos.mpr w),min_eq_right r,sub_self]
    · rw [min_eq_left w,max_eq_right (sub_nonneg.mpr w),min_sub_sub_right]
  rw [← eq]
  exact b v hv g hg z

theorem separation (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2) (p : ∀ i, 0 ≤ ε i)
    {D δ : ℝ} (z : Tendsto (fun i => F.penalty e (d i) (k i) (ε i)) atTop (𝓝 D))
    (l : δ < D) :
    ∀ᶠ i in atTop, exp (δ*k i)*F.reading 0 (d i) (k i) (ε i) < F.reading e (d i) (k i) (ε i) := by
  filter_upwards [z.eventually_const_lt l] with i a
  have b := F.reading_pos base (hd i) (p i)
  have u := F.reading_pos h (hd i) (p i)
  rw [← lt_div_iff₀ b,← lt_log_iff_exp_lt (div_pos u b)]
  exact (lt_div_iff₀ (show 0 < (k i:ℝ) by exact_mod_cast hp i)).mp a

theorem exponential_loss (h : e ∈ Set.Icc (0:ℝ) (1/64)) (pe : 0 < e)
    (c : F.l = Threshold.critical F.a F.b) (small : 12000*e ≤ F.g)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k) :
    ∀ᶠ i in atTop, exp (e^2*F.g/4*k i)*F.reading 0 (d i) (k i) 0 <
      F.reading e (d i) (k i) 0 := by
  have a := F.critical_penalty h c small hk hp hd j
  exact F.separation h hp hd (ε := fun _ => 0) (fun _ => le_rfl) a.2.2.1
    (by linarith [a.1,mul_pos (pow_pos pe 2) (F.critical_order h c small).1])

#print axioms penalty_limit
#print axioms critical_penalty
#print axioms separation
#print axioms exponential_loss
end
end Passive.Ellipse.Family
