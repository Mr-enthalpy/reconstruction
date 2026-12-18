import Passive.Grid

namespace Passive.Charge
noncomputable section
open Finset Real MeasureTheory Arc
variable {n : ℕ} {a b : ℝ}

private def node (i : Fin n) : ℝ := 7/8 + i.val / (8*(n:ℝ))

private theorem node_range (i : Fin n) : 7/8 ≤ node i ∧ node i ≤ 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  unfold node
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  have q : (i.val:ℝ)/(8*n) ≤ 1/8 :=
    (div_le_iff₀ (by positivity : 0 < 8*(n:ℝ))).mpr (by linarith)
  linarith

private def angleAt (i : Fin n) : Angle :=
  ⟨arccos (node i),arccos_nonneg _,(arccos_le_pi _).trans (by linarith [pi_pos])⟩

private theorem node_cos (i : Fin n) : cos (angleAt i) = node i :=
  cos_arccos (by linarith [(node_range i).1]) (node_range i).2

private theorem project (i : Fin n) : (arcY (angleAt i)).re = 2*(node i)^2-1 := by
  change (Complex.exp (2*Complex.I*((angleAt i).val:ℂ))).re = _
  rw [show 2*Complex.I*((angleAt i).val:ℂ) =
    (((2*(angleAt i).val:ℝ)):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re,cos_two_mul,node_cos]

private theorem line (a b : ℝ) (i : Fin n) :
    (arcX a b (angleAt i)).re = -((a+b)/2+(b-a)/2*node i) := by
  change (-(point a b (angleAt i) : ℂ)).re = _
  rw [Complex.neg_re,Complex.ofReal_re,point,node_cos]

private theorem real_diff (u v : ℂ) : u.re - v.re ≤ ‖u-v‖ := by
  rw [← Complex.sub_re]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

private theorem spacingX (a b : ℝ) (i j : Fin n) :
    (b-a)/16*((j.val:ℝ)-i.val)/n ≤ ‖arcX a b (angleAt j)-arcX a b (angleAt i)‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (real_diff _ _)
  rw [line,line]
  unfold node
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)

private theorem spacingY (i j : Fin n) (h : i < j) :
    1/8*((j.val:ℝ)-i.val)/n ≤ ‖arcY (angleAt j)-arcY (angleAt i)‖ := by
  apply le_trans _ (real_diff _ _)
  rw [project,project]
  have eq : 1/8*((j.val:ℝ)-i.val)/n = node j - node i := by
    unfold node
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have d : 0 ≤ node j-node i := by
    rw [← eq]
    have e : (i.val:ℝ) ≤ j.val := by exact_mod_cast h.le
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr e)) (by positivity)
  rw [eq]
  nlinarith [mul_nonneg d (show 0 ≤ 2*(node j+node i)-1 by
    linarith [(node_range j).1,(node_range i).1])]

theorem arc_finite (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    feasible (arcX a b) arcY s
      (mix s (2*(1-log ((b-a)/16))+1) (-log (1/2)) (2*(1-log (1/8))+1)) := by
  apply (simultaneous _ _ hs hu _).mpr
  intro m
  let n := m+1
  have hn : 0 < n := by omega
  obtain ⟨μ,h⟩ := empirical hn univ angleAt
  have q : 0 < (n:ℝ)^2 := by positivity
  have bd (x y : C(Angle, ℂ)) (B : ℝ)
      (e : (∑ i : Fin n, ∑ j : Fin n, cap m (x (angleAt i)) (y (angleAt j))) ≤ (n:ℝ)^2 * B) :
      part x y m (μ,μ) ≤ B := by
    rw [← empirical_pair x y h h,card_univ,Fintype.card_fin,← mul_assoc,← sq] at e
    exact (mul_le_mul_iff_right₀ q).mp e
  refine ⟨(μ,μ),mix_mono hs hu (bd (arcX a b) (arcX a b) _ ?_)
    (bd (arcX a b) arcY _ ?_) (bd arcY arcY _ ?_)⟩
  · exact grid_cost hn (by linarith) (by linarith) _ (fun i j _ => spacingX a b i j) _ (by omega)
  · have g (i j : Fin n) : cap m (arcX a b (angleAt i)) (arcY (angleAt j)) ≤ -log (1/2) := by
      apply neg_le_neg
      apply log_le_log (by norm_num)
      apply le_trans _ (le_max_right ..)
      rw [norm_sub_rev]
      apply le_trans _ (real_diff _ _)
      rw [project,line]
      have y : (1:ℝ)/2 ≤ 2*(node j)^2 - 1 := by nlinarith [(node_range j).1]
      linarith [mul_nonneg (sub_nonneg.mpr ab.le) (show 0 ≤ node i by linarith [(node_range i).1])]
    have e := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => g i j
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq] using e
  · exact grid_cost hn (by norm_num) (by norm_num) _ spacingY _ (by omega)

#print axioms arc_finite
end
end Passive.Charge
