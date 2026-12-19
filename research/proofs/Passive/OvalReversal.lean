import Passive.OvalShort

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real
variable (F : Family) {e γ : ℝ} {u v k : ℕ → ℕ} {ε : ℕ → ℝ}

theorem loss (h : e ∈ Set.Icc (0:ℝ) (1/64)) (p : 0 < e)
    (l : F.l < 1)
    (small : 12000*e ≤ F.f ∨ F.l = Threshold.critical F.a F.b ∧ 12000*e ≤ F.g) :
    F.shortValue 0 < F.shortValue e ∧ F.value e < F.value 0 := by
  refine ⟨(F.short_sign h p).1 l,?_⟩
  rcases small with a|⟨b,c⟩
  · have pos : 0 < F.f := by linarith
    nlinarith [F.above h a]
  · have b1 := F.critical_order h b c
    linarith [b1.2.1,mul_pos (pow_pos p 2) b1.1]

theorem plateau_le_short (h : e ∈ Set.Icc (0:ℝ) (1/64)) : F.value e ≤ F.shortValue e := by
  let I := F.segment h
  let k := fun i : ℕ => i+1
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hp : ∀ i, 0 < k i := fun i => Nat.succ_pos _
  have r := Long.ref_ratio hk hp (M := 1) zero_lt_one
  simp only [one_mul,Nat.cast_one,div_one] at r
  have a := I.edge_width hk hp (fun i => by omega : ∀ i, k i < k i+2) r
  have b := Rates.product (Rates.constant hk (by norm_num : (0:ℝ) < 130/63*4))
    (I.fixed_width hk hp (le_refl 2)) (fun _ => by norm_num) (fun _ => I.width_nn _ _)
  rw [one_mul] at b
  rw [value,dif_pos h,F.short_formula h,← neg_le_neg_iff,← exp_le_exp]
  apply le_of_tendsto_of_tendsto' a b
  intro i
  apply rpow_le_rpow (I.normal_pos (by omega : k i < k i+2)).le _ (by positivity)
  have t := I.width_cut (by omega : 0 < k i+2) (by omega : k i+2 ≤ 2*k i+2) (k i)
  linarith [t,(I.comparison (k i) (k i+2)).2]

theorem noise_iff (a : F.shortValue 0 < F.shortValue e) (b : F.value e < F.value 0) :
    min (F.shortValue 0) γ < min (F.shortValue e) γ ∧ min (F.value e) γ < min (F.value 0) γ ↔
      F.shortValue 0 < γ := by
  have m {x y : ℝ} (h : x < y) : min x γ < min y γ ↔ x < γ := by
    constructor
    · intro j
      by_contra! g
      rw [min_eq_right g,min_eq_right (g.trans h.le)] at j
      exact lt_irrefl _ j
    · intro j
      rw [min_eq_left j.le]
      exact lt_min h j
  rw [m a,m b]
  have z := F.plateau_le_short (e := 0) (by constructor <;> norm_num)
  exact ⟨And.left,fun h => ⟨h,(b.trans_le z).trans h⟩⟩

private theorem order {a b x y : ℝ} {d k : ℕ} (ha : a ∈ Set.Icc (0:ℝ) (1/64))
    (hb : b ∈ Set.Icc (0:ℝ) (1/64)) (hp : 0 < k) (hd : k < d+2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (z : F.index a d k x < F.index b d k y) :
    F.reading b d k y < F.reading a d k x := by
  have t : 0 < (k:ℝ) := by exact_mod_cast hp
  rw [index,index,div_lt_div_iff_of_pos_right t,neg_lt_neg_iff] at z
  exact (log_lt_log_iff (F.reading_pos hb hd hy) (F.reading_pos ha hd hx)).mp z

theorem reversal (h : e ∈ Set.Icc (0:ℝ) (1/64)) (p : 0 < e)
    (l : F.l < 1)
    (small : 12000*e ≤ F.f ∨ F.l = Threshold.critical F.a F.b ∧ 12000*e ≤ F.g)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hu : ∀ i, k i < u i+2) (hv : ∀ i, k i < v i+2)
    (a : Tendsto (fun i => Quantile.mass (u i+2) (k i)) atTop (𝓝 1))
    (b : Segment.plateauWindow v k) :
    (∀ᶠ i in atTop, F.reading e (u i) (k i) 0 < F.reading 0 (u i) (k i) 0 ∧
      F.reading 0 (v i) (k i) 0 < F.reading e (v i) (k i) 0) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      F.shortValue 0 < γ →
      ∀ᶠ i in atTop, F.reading e (u i) (k i) (ε i) < F.reading 0 (u i) (k i) (ε i) ∧
        F.reading 0 (v i) (k i) (ε i) < F.reading e (v i) (k i) (ε i)) := by
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/64) := by constructor <;> norm_num
  have su := F.equation25 z hk hp hu a
  have tu := F.equation25 h hk hp hu a
  have sv := F.plateau_index z hk hp hv b
  have tv := F.plateau_index h hk hp hv b
  obtain ⟨x,y⟩ := F.loss h p l small
  constructor
  · filter_upwards [su.1.eventually_lt tu.1 x,tv.1.eventually_lt sv.1 y] with i r s
    exact ⟨F.order z h (hp i) (hu i) le_rfl le_rfl r,F.order h z (hp i) (hv i) le_rfl le_rfl s⟩
  · intro w pw g pg r q
    have m := (F.noise_iff x y).mpr q
    filter_upwards [(su.2 w pw g pg r).eventually_lt (tu.2 w pw g pg r) m.1,
      (tv.2 w pw g pg r).eventually_lt (sv.2 w pw g pg r) m.2] with i c d
    exact ⟨F.order z h (hp i) (hu i) (pw i).le (pw i).le c,
      F.order h z (hp i) (hv i) (pw i).le (pw i).le d⟩

#print axioms loss
#print axioms plateau_le_short
#print axioms noise_iff
#print axioms reversal
end
end Passive.Ellipse.Family
