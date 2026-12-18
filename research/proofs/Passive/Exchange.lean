import Passive.Widths
import Mathlib.Data.Finset.Max

/-! Finite certificates for widths. A dual test attached to each one
of k+1 samples annihilates all other samples. -/
namespace Passive.Leak
noncomputable section
open Finset
variable {n k : ℕ} {I : Type} {x : I → V n} {D B : ℝ}

theorem dependence (v : Fin (k+1) → V k) :
    ∃ (a : Fin (k+1) → ℝ) (j : Fin (k+1)), (∑ i, a i • v i) = 0 ∧
      0 < |a j| ∧ ∀ i, |a i| ≤ |a j| := by
  have h : ¬ LinearIndependent ℝ v := by
    intro p
    have f := p.fintype_card_le_finrank
    simp [V] at f
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨a,ha,i,hi⟩ := h
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun l => |a l|) univ_nonempty
  exact ⟨a,j,ha,(abs_pos.mpr hi).trans_le (hj i (mem_univ _)),fun l => hj l (mem_univ _)⟩

theorem dual_lower (s : Fin (k+1) → I) (T : Fin (k+1) → V n →ₗ[ℝ] ℝ)
    (bound : ∀ i y, |T i y| ≤ len y) (off : ∀ i j, j ≠ i → T i (x (s j)) = 0)
    (diag : ∀ i, D ≤ |T i (x (s i))|)
    (hB : 0 < B) (box : ∀ i, len (x (s i)) ≤ B) :
    D ≤ ((k : ℝ)+1)*B*width k x := by
  apply fit_inf (by positivity)
  rintro r ⟨hr,A,h⟩
  choose v hv using fun i => h (s i)
  obtain ⟨a,j,ha,hj,mx⟩ := dependence v
  have eq : ∑ i, a i * T j (x (s i)-A (v i)) = a j*T j (x (s j)) := by
    have z : ∑ i, a i * T j (A (v i)) = 0 := by
      have p := congrArg (fun z => T j (A z)) ha
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using p
    simp only [map_sub,mul_sub,sum_sub_distrib,z,sub_zero]
    exact sum_eq_single_of_mem j (mem_univ _) fun i _ hi => by rw [off j i hi,mul_zero]
  have lim (i : Fin (k+1)) : |a i*T j (x (s i)-A (v i))| ≤ |a j| * (r*B) := by
    rw [abs_mul]
    exact mul_le_mul (mx i) ((bound j _).trans ((hv i).trans
      (mul_le_mul_of_nonneg_left (box i) hr))) (abs_nonneg _) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ hj
  calc
    _ ≤ |a j| * |T j (x (s j))| := mul_le_mul_of_nonneg_left (diag j) hj.le
    _ = |∑ i, a i*T j (x (s i)-A (v i))| := by rw [eq,abs_mul]
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => lim i))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem len_sum {m : ℕ} (z : Fin m → V n) :
    len (∑ i, z i) ≤ ∑ i, len (z i) := by
  induction m with
  | zero => simp [len,E]
  | succ m ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact (tri _ _).trans (add_le_add le_rfl (ih (fun i => z i.succ)))

theorem exchange_upper {m : ℕ} (S : V k →ₗ[ℝ] V n) (hD : 0 ≤ D)
    (unit : ∀ i, 1 ≤ len (x i))
    (cert : ∀ i, ∃ (a : V k) (z : Fin m → V n),
      x i - S a = ∑ j, z j ∧ ∀ j, len (z j) ≤ D) :
    width k x ≤ m*D := by
  apply below
  refine ⟨by positivity,S,?_⟩
  intro i
  obtain ⟨a,z,hz,b⟩ := cert i
  refine ⟨a,?_⟩
  rw [hz]
  apply (len_sum z).trans
  have h := sum_le_sum (s := univ) (fun j _ => b j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans (le_mul_of_one_le_right (by positivity) (unit i))

#print axioms dependence
#print axioms dual_lower
#print axioms exchange_upper
end
end Passive.Leak
