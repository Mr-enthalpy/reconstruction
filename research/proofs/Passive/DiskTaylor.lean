import Passive.NodeEdgeRate

namespace Passive.DiskWindow
noncomputable section
open Leak Long Finset Real
variable {δ u : ℝ} {d k : ℕ}

def term (j l : ℕ) (x : ℝ) := x * (-1:ℝ)^(j-l) * (j.choose l:ℝ)

theorem tail (h : |1-u| ≤ δ) (hd : δ ≤ 1) (j k : ℕ) :
    |(-u)^j - ∑ l ∈ range k, term j l ((1-u)^l)| ≤ δ^k * 2^j := by
  have p := (abs_nonneg _).trans h
  have e : (-u)^j = ∑ l ∈ range (j+1), term j l ((1-u)^l) := by
    rw [show -u = 1-u+(-1) by ring,add_pow]
    rfl
  rw [e]
  rcases le_total (j+1) k with a|a
  · rw [sum_subset (f := fun l => term j l ((1-u)^l)) (range_mono a) (by
      intro l _ hl
      have g := not_lt.mp (mt mem_range.mpr hl)
      simp [term,Nat.choose_eq_zero_of_lt (by omega : j < l)]),sub_self,abs_zero]
    positivity
  rw [← sum_sdiff_eq_sub (range_mono a)]
  apply (abs_sum_le_sum_abs _ _).trans
  have count : (∑ l ∈ range (j+1), (j.choose l:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [← count,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := range (j+1))
    (t := range k)) (by intros; positivity))
  apply sum_le_sum
  intro l hl
  have q := not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hl).2)
  simp only [term,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) h l).trans
    (pow_le_pow_of_le_one p hd q)) (by positivity)

def jet (d k : ℕ) : V k →ₗ[ℝ] V (d+1) where
  toFun x j := ∑ l, term j.val l.val (x l)
  map_add' x y := by ext; simp [term,add_mul,sum_add_distrib]
  map_smul' c x := by ext; simp [term,mul_sum,mul_assoc]

theorem one_le (u : ℝ) (d : ℕ) : 1 ≤ len (powers (d+1) u) := by
  rw [← sq_le_sq₀ zero_le_one (pos _),sq,E]
  exact le_trans (by change 1^2 ≤ ((-u)^0)^2; simp)
    (single_le_sum (f := fun i => (powers (d+1) u i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ 0))

theorem short {I : Type} (x : I → ℝ) (h : ∀ t, |1-x t| ≤ δ)
    (p : 0 ≤ δ) (hd : δ ≤ 1) (d k : ℕ) :
    width k (fun t => powers (d+1) (x t)) ≤ δ^k * 4^d := by
  refine below ⟨by positivity,jet d k,fun t => ⟨fun l => (1-x t)^l.val,?_⟩⟩
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le (x t) d))
  let y := powers (d+1) (x t) - jet d k (fun l => (1-x t)^l.val)
  have b (j : Fin (d+1)) : |y j| ≤ δ^k * 2^d := by
    have g := tail (h t) hd j.val k
    rw [← Fin.sum_univ_eq_sum_range] at g
    exact g.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt)) (by positivity))
  have a : len y ≤ ∑ j, |y j| := by
    rw [← sq_le_sq₀ (pos _) (sum_nonneg fun j _ => abs_nonneg _) ,sq]
    simpa only [E,sq_abs] using sum_sq_le_sq_sum_of_nonneg
      (s := univ) (f := fun j => |y j|) (fun j _ => abs_nonneg _)
  apply (a.trans (sum_le_sum fun j _ => b j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have le : ((d+1:ℕ):ℝ) ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ δ^k * 2^d)).trans
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

#print axioms tail
#print axioms short
end
end Passive.DiskWindow
