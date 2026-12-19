import Passive.OvalEdgeLimit
import Passive.OvalPenalty

namespace Passive.Ellipse.Family
noncomputable section
open Filter Topology Real
variable (F : Family) {e : ℝ} {d k : ℕ → ℕ}

def shortArg (e : ℝ) :=
  (2*(1+e)+(1+F.l*e)*(F.a+F.b))/((1+F.l*e)*(F.b-F.a))

def shortValue (e : ℝ) := Exterior.height (F.shortArg e)

theorem short_formula (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    F.shortValue e = Exterior.endpoint (F.segment h).left (F.segment h).right := by
  have p : 0 < 1+e := by linarith [h.1]
  have r : 0 < 1+F.l*e := by linarith [mul_nonneg F.p h.1]
  have g := sub_pos.mpr F.ab
  unfold shortValue shortArg Exterior.endpoint
  congr 1
  simp only [Segment.left,Segment.right,segment,flux,← sub_div]
  rw [← mul_sub]
  field_simp
  ring

theorem short_change (h : e ∈ Set.Icc (0:ℝ) (1/64)) :
    F.shortArg e - F.shortArg 0 = 2*e*(1-F.l)/((1+F.l*e)*(F.b-F.a)) := by
  have r : 0 < 1+F.l*e := by linarith [mul_nonneg F.p h.1]
  have g := sub_pos.mpr F.ab
  simp only [shortArg,mul_zero,add_zero,one_mul]
  rw [sub_eq_iff_eq_add,div_eq_iff (mul_pos r g).ne',add_mul _ _ ((1+F.l*e)*(F.b-F.a)),div_mul_cancel₀ _ (mul_pos r g).ne',
    mul_left_comm _ (1+F.l*e),div_mul_cancel₀ _ g.ne']
  ring

theorem short_sign (h : e ∈ Set.Icc (0:ℝ) (1/64)) (pe : 0 < e) :
    (F.l < 1 → F.shortValue 0 < F.shortValue e) ∧
    (F.l = 1 → F.shortValue 0 = F.shortValue e) := by
  have a : 1 ≤ F.shortArg 0 := by
    simp only [shortArg,mul_zero,add_zero,one_mul]
    rw [le_div_iff₀ (sub_pos.mpr F.ab)]
    linarith [F.lo]
  have m := F.short_change h
  constructor
  · intro l
    have r : 0 < 1+F.l*e := by linarith [mul_nonneg F.p h.1]
    have g := sub_pos.mpr F.ab
    have q : F.shortArg 0 < F.shortArg e :=
      sub_pos.mp (m.symm ▸ div_pos (mul_pos (by positivity) (sub_pos.mpr l)) (mul_pos r g))
    obtain ⟨u,v⟩ := Exterior.inverse a
    obtain ⟨y,z⟩ := Exterior.inverse (a.trans q.le)
    rw [← v,← z,cosh_lt_cosh,abs_of_nonneg u,abs_of_nonneg y] at q
    exact q
  · intro l
    rw [l,sub_self,mul_zero,zero_div] at m
    exact congrArg Exterior.height (sub_eq_zero.mp m).symm

theorem equation25 (h : e ∈ Set.Icc (0:ℝ) (1/64))
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2)
    (j : Tendsto (fun i => Quantile.mass (d i+2) (k i)) atTop (𝓝 1)) :
    Tendsto (fun i => F.index e (d i) (k i) 0) atTop (𝓝 (F.shortValue e)) ∧
    (∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → ∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun i => -log (ε i)/(k i:ℝ)) atTop (𝓝 γ) →
      Tendsto (fun i => F.index e (d i) (k i) (ε i)) atTop (𝓝 (min (F.shortValue e) γ))) := by
  rw [F.short_formula h]
  exact F.reading_limit h hk hp hd ((F.segment h).edge_width hk hp hd j)

#print axioms short_formula
#print axioms short_sign
#print axioms equation25
end
end Passive.Ellipse.Family
