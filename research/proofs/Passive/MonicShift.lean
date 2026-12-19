import Passive.MonicMinimum
namespace Passive.Monic
noncomputable section
open Sensor Arc Real Cosine
variable {a b z : ℝ} {n : ℕ}

def shift (p : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 (fun i => p i))

theorem shift_last (p : Space (n+1)) :
    shift p (Fin.last (n+1)) = p (Fin.last n) := by
  change shift p (Fin.last n).succ = _
  simp [shift]

theorem shift_norm (p : Space n) : ‖shift p‖^2 = ‖p‖^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,shift]

theorem shift_dot (p : Space n) (x : ℝ) :
    inner ℝ (raw (n+1) 0 x) (shift p) = (-x)*inner ℝ (raw n 0 x) p := by
  rw [raw_dot,raw_dot,Fin.sum_univ_succ,raw_zero,raw_zero,Finset.mul_sum]
  simp [shift,geom,pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contract (l : 0 ≤ a) (h : a < b) (u : b ≤ 1) (f : 0 < z) (p : Space n) :
    inner ℝ (shift p) (G h z _ (shift p)) ≤ inner ℝ p (G h z _ p) := by
  rw [pair,pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,shift_norm]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ f.le
  have g : Continuous (fun θ => inner ℝ (raw n 0 (point a b θ)) p) :=
    ((family n h 0).series p).cont
  have j : Continuous (fun θ => inner ℝ (raw (n+1) 0 (point a b θ)) (shift p)) :=
    ((family (n+1) h 0).series _).cont
  apply avg_le (j.mul j) (g.mul g)
  intro θ
  rw [shift_dot,← sq,mul_pow,neg_sq,← sq]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (l.trans (inside h θ).1) ((inside h θ).2.trans u))

theorem decreasing (l : 0 ≤ a) (h : a < b) (u : b ≤ 1) (f : 0 < z) :
    Antitone (pivot h z) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨v,i,k,_⟩ := minimum h f n
  obtain ⟨_,_,_,g⟩ := minimum h f (n+1)
  exact (g (shift v) ((shift_last v).trans i)).trans ((contract l h u f v).trans_eq k)

#print axioms decreasing
end
end Passive.Monic
