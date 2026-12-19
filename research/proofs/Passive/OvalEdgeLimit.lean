import Passive.OvalEdgeHigh

namespace Passive.Ellipse.Segment
noncomputable section
open Filter Topology Real Quantile Arc Principal Rates
variable {e : ℝ} (I : Segment e) {d k : ℕ → ℕ}

theorem raw_width {n j : ℕ} (hk : j < n+2) :
    √(row n I.ab e j)/2 ≤ I.normalWidth j (n+2) ∧
    I.normalWidth j (n+2) ≤ √(2*((n+2:ℕ):ℝ)-1)*√(row n I.ab e j) := by
  let M := family (n+2) I.ab e
  have a := M.scaled hk (fun t => ‖M.P t‖) zero_lt_one (by norm_num : (0:ℝ) < 2)
    (fun t => raw_size (I.range t.property) n)
  rw [relative,div_one] at a
  rw [at_index I.ab e hk]
  exact a

theorem edge_spectrum (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 1)) :
    Tendsto (fun i => -log (row (d i) I.ab e (k i))/(2*(k i:ℝ))) atTop
      (𝓝 (Exterior.endpoint I.left I.right)) := by
  have a := Exterior.edge (L := fun i => √(row (d i) I.ab e (k i))/2)
    I.left_nn I.sep_edge hk hp hd r
    (fun i => div_pos (sqrt_pos.mpr (row_pos _ _ _ _)) (by norm_num))
    (fun i => by dsimp only; rw [at_index I.ab e (hd i)]; exact I.edge_low (hd i))
    (fun h l u i => by dsimp only; rw [at_index I.ab e (hd i)]; exact I.edge_high l u (hd i))
  have b : Tendsto (fun i => log 2/(k i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  have g := a.sub b
  rw [sub_zero,← Exterior.at_one] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [log_div (sqrt_pos.mpr (row_pos _ _ _ _)).ne' (by norm_num),log_sqrt (row_pos _ _ _ _).le]
  ring

theorem edge_width (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 1)) :
    Rate k (fun i => I.normalWidth (k i) (d i+2)) (exp (-Exterior.endpoint I.left I.right)) := by
  obtain ⟨v,p,u⟩ := Arc.ratio_bound hp zero_lt_one r
  apply Rates.spectrum hk hp (fun i => row_pos _ _ _ _) (I.edge_spectrum hk hp hd r)
    (by norm_num : (0:ℝ) < 1/2) p
  intro i
  have a := I.raw_width (hd i)
  refine ⟨by linarith [a.1],a.2.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (u i) (sqrt_nonneg _)

#print axioms edge_spectrum
#print axioms edge_width
end
end Passive.Ellipse.Segment
