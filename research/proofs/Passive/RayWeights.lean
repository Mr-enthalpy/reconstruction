import Passive.Cardinal

/-! Extrapolation from n exterior samples at quadratically spaced depths.
The evaluation functional has ℓ¹ norm at most 2n, even at the excluded endpoint. -/
namespace Passive.Ray
noncomputable section
open Finset Polynomial
variable {i n : ℕ}

theorem minus (b : i ≤ n) :
    ∏ j ∈ (Icc 1 n).erase i, (j:ℝ)/|(i:ℝ)-j| = n.choose i := by
  induction n, b using Nat.le_induction with
  | base =>
    let S := (Icc 1 i).erase i
    have mem (j : ℕ) (e : j ∈ S) : 1 ≤ j ∧ j < i := by
      simp only [S,mem_erase,mem_Icc] at e
      omega
    have h (j : ℕ) (e : j ∈ S) : i-j ∈ S := by
      have := mem j e
      simp only [S,mem_erase,mem_Icc]
      omega
    have q (j : ℕ) (e : j ∈ S) : i-(i-j) = j := by have := mem j e;omega
    have eq : ∏ j ∈ S, |(i:ℝ)-j| = ∏ j ∈ S, (j:ℝ) := by
      refine prod_nbij' (fun j => i-j) (fun j => i-j) h h q q ?_
      intro j e
      have u := (mem j e).2.le
      rw [Nat.cast_sub u,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast u))]
    have p : (∏ j ∈ S, (j:ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j e => by exact_mod_cast (show j ≠ 0 by have := mem j e;omega)
    rw [prod_div_distrib,eq,div_self p,Nat.choose_self,Nat.cast_one]
  | succ n hn ih =>
    have ins : insert (n+1) (Icc 1 n) = Icc 1 (n+1) :=
      Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (by simp)
    rw [← ins,erase_insert_of_ne (by omega),
      prod_insert (by simp),ih]
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at e
    have l : (i:ℝ) < ↑(n+1) := by exact_mod_cast (show i < n+1 by omega)
    rw [abs_of_neg (sub_neg.mpr l),neg_sub,div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr l).ne']
    rw [mul_comm]
    exact e

theorem plus (n i : ℕ) :
    ∏ j ∈ Icc 1 n, (j:ℝ)/((i:ℝ)+j) = (↑((i+n).choose i) : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),ih,← add_assoc i n 1]
    have e := Nat.choose_mul_succ_eq (i+n) i
    rw [show i+n+1-i = n+1 by omega] at e
    have v := congrArg (Nat.cast : ℕ → ℝ) e
    rw [Nat.cast_mul,Nat.cast_mul,add_assoc i n 1,Nat.cast_add i (n+1)] at v
    have p : 0 < (↑((i+n).choose i) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ i+n)
    have q : 0 < (↑((i+n+1).choose i) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ i+n+1)
    rw [← add_assoc i n 1] at v
    field_simp
    linarith

theorem weights (a : 1 ≤ i) (b : i ≤ n) :
    ∏ j ∈ (Icc 1 n).erase i, (j:ℝ)^2/|(i:ℝ)^2-(j:ℝ)^2| ≤ 2 := by
  have eq : ∏ j ∈ (Icc 1 n).erase i, (j:ℝ)/((i:ℝ)+j) =
      2*(↑((i+n).choose i) : ℝ)⁻¹ := by
    have v := plus n i
    rw [← prod_erase_mul _ _ (mem_Icc.mpr ⟨a,b⟩)] at v
    have p : 0 < (i:ℝ) := by exact_mod_cast a
    rw [show (i:ℝ)/(i+i) = 1/2 by field_simp;ring] at v
    linarith
  have g : 0 < (↑((i+n).choose i) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ i+n)
  calc
    _ = (∏ j ∈ (Icc 1 n).erase i, (j:ℝ)/|(i:ℝ)-j|) *
        ∏ j ∈ (Icc 1 n).erase i, (j:ℝ)/((i:ℝ)+j) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun j _ => ?_
          rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+j),div_mul_div_comm,sq,mul_comm |(i:ℝ)-j|]
    _ ≤ _ := by
      rw [minus b,eq,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ g]
      have e : (n.choose i : ℝ) ≤ ↑((i+n).choose i) := by
        exact_mod_cast Nat.choose_le_choose i (by omega : n ≤ i+n)
      linarith

#print axioms weights
end
end Passive.Ray
