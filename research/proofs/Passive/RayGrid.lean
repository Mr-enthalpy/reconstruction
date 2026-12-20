import Passive.RayFold

namespace Passive.Ray
noncomputable section
open Real Set Period
variable {k : ℕ} {r s x y : ℝ}

theorem separated (u : Fin k → ℝ) (p : 0 < r) :
    ∃ x ∈ Icc 0 r, ∀ i, r/(2*((k:ℝ)+1)) ≤ |x-u i| := by
  let d := r/((k:ℝ)+1)
  have dp : 0 < d := by unfold d;positivity
  let f (i : Fin (k+1)) := (i.val:ℝ)*d
  have h (i : Fin (k+1)) : f i ∈ Icc 0 r := by
    refine ⟨mul_nonneg (by positivity) dp.le,?_⟩
    have v : (i.val:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast i.isLt.le
    exact (mul_le_mul_of_nonneg_right v dp.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  have g (i j : Fin (k+1)) (e : i < j) : f i+d ≤ f j := by
    have v : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
    simpa only [add_mul,one_mul,f] using mul_le_mul_of_nonneg_right v dp.le
  rw [show r/(2*((k:ℝ)+1)) = d/2 by unfold d;rw [div_div, mul_comm]]
  by_contra! bad
  choose a b using fun i => bad (f i) (h i)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have m := abs_lt.mp (b i)
  have n := abs_lt.mp (b j)
  rw [e] at m
  rcases ne.lt_or_gt with z|z
  · linarith [g i j z]
  · linarith [g j i z]

theorem denom_pos (q : r < 1) (a : x ∈ Icc 0 r) (b : y ∈ Icc 0 r) :
    0 < 1-y*x := by nlinarith [a.1,a.2,b.1,b.2]

theorem rho_floor (q : r < 1) (a : x ∈ Icc 0 r) (b : y ∈ Icc 0 r) :
    |x-y| ≤ rho x y := by
  have p := denom_pos q a b
  rw [rho,abs_div,abs_of_pos p,le_div_iff₀ p]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg b.1 a.1))

def dropCost (k : ℕ) := k*(2*log 2+2+log (2*((k:ℝ)+1)))

theorem coarse (p : 0 < r) (q : r < 1) {u : Fin k → ℝ} (hu : ∀ i, u i ∈ Icc 0 r) :
    ∃ x ∈ Icc 0 r, exp (-(k:ℝ)*ratio r-dropCost k) ≤ ∏ i, rho x (u i) := by
  obtain ⟨x,l,w⟩ := separated u p
  refine ⟨x,l,?_⟩
  let d := r/(2*((k:ℝ)+1))
  have dp : 0 < d := by unfold d; positivity
  have b : ∏ _i : Fin k, d ≤ ∏ i, rho x (u i) :=
    Finset.prod_le_prod (fun _ _ => dp.le) fun i _ => (w i).trans (rho_floor q l (hu i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_log dp,← exp_nat_mul] at b
  apply le_trans _ b
  rw [exp_le_exp,dropCost,show log d = _ from log_div p.ne' (by positivity : 2*((k:ℝ)+1) ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left (ratio_log p q).1 (Nat.cast_nonneg (α := ℝ) k)]

#print axioms coarse
end
end Passive.Ray
