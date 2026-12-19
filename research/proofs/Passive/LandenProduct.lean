import Passive.LandenBranch
import Passive.LandenCaps

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem dist_fold (x y : I.normal.X) :
    distR (I.fold x) (I.fold y) = distR x y * distR x (I.flip y) := by
  obtain ⟨a,b⟩ := I.factors x y
  have p := sep (box x).1 (box x).2 I.pos.le I.half
  unfold distR
  rw [a,b,abs_div,abs_mul,abs_of_pos p,div_div_div_cancel_right₀ p.ne',
    abs_sub_comm (I.flip y).val,mul_div_mul_comm]

theorem split_fold (n : ℕ) (x y : I.normal.X) :
    I.folded.K n (I.fold x,I.fold y) ≤ I.normal.K n (x,y) + I.normal.K n (x,I.flip y) ∧
    I.normal.K n (x,y) + I.normal.K n (x,I.flip y) ≤ I.folded.K (2*n) (I.fold x,I.fold y) := by
  simp only [to_costD,I.dist_fold]
  exact split_cap n (inside x y) (inside x (I.flip y))

def costμ (μ : Measure I.X) (n : ℕ) := ∫ p, I.K n p ∂μ.prod μ

theorem fold_cost {μ : Measure I.normal.X} [IsProbabilityMeasure μ] (h : μ.map I.flip = μ)
    (n : ℕ) :
    I.folded.costμ (μ.map I.fold) n ≤ 2 * I.normal.costμ μ n ∧
    2 * I.normal.costμ μ n ≤ I.folded.costμ (μ.map I.fold) (2*n) := by
  let f := Prod.map I.fold I.fold
  let g := Prod.map (id : I.normal.X → I.normal.X) I.flip
  have c : Continuous f := (I.fold_cont.comp continuous_fst).prodMk
    (I.fold_cont.comp continuous_snd)
  have d : Continuous g := continuous_fst.prodMk (I.flip_cont.comp continuous_snd)
  have eq (k : ℕ) : I.folded.costμ (μ.map I.fold) k =
      ∫ p, I.folded.K k (f p) ∂μ.prod μ := by
    rw [costμ,Measure.map_prod_map μ μ I.fold_cont.measurable I.fold_cont.measurable,
      integral_map c.measurable.aemeasurable (I.folded.K k).continuous.aestronglyMeasurable]
  have s : (μ.prod μ).map g = μ.prod μ := by
    rw [show g = Prod.map id I.flip from rfl,← Measure.map_prod_map μ μ measurable_id
      I.flip_cont.measurable,Measure.map_id,h]
  have t : (∫ p, I.normal.K n (g p) ∂μ.prod μ) = I.normal.costμ μ n := by
    rw [← integral_map d.measurable.aemeasurable (I.normal.K n).continuous.aestronglyMeasurable,
      s,costμ]
  have i : Integrable (I.normal.K n) (μ.prod μ) :=
    (I.normal.K n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j : Integrable (fun p => I.normal.K n (g p)) (μ.prod μ) :=
    ((I.normal.K n).continuous.comp d).integrable_of_hasCompactSupport (.of_compactSpace _)
  have u (k) : Integrable (fun p => I.folded.K k (f p)) (μ.prod μ) :=
    ((I.folded.K k).continuous.comp c).integrable_of_hasCompactSupport (.of_compactSpace _)
  have l := integral_mono (u n) (i.add j) (fun p => (I.split_fold n p.1 p.2).1)
  have r := integral_mono (i.add j) (u (2*n)) (fun p => (I.split_fold n p.1 p.2).2)
  simp only [Pi.add_apply,integral_add i j,t] at l r
  rw [eq,eq,two_mul]
  exact ⟨l,r⟩

#print axioms fold_cost
end
end Passive.Ellipse.Rim
