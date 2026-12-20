import Passive.RayAmplify

namespace Passive.Ray
noncomputable section
open Real Period Finset
variable {n k : ℕ} {r : ℝ}

def pairs (u : Fin n → ℝ) := ∏ i, ∏ j ∈ univ.erase i, rho (u i) (u j)

def omitted (u : Fin n → ℝ) (i : Fin n) :=
  ∏ j ∈ univ.erase i, ∏ l ∈ (univ.erase j).erase i, rho (u j) (u l)

theorem remove (u : Fin n → ℝ) (i : Fin n) :
    pairs u = (∏ j ∈ univ.erase i, rho (u i) (u j))^2 * omitted u i := by
  unfold pairs omitted
  rw [← mul_prod_erase _ _ (mem_univ i),sq,mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j hj
  have e : i ∈ univ.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩
  rw [← mul_prod_erase _ (fun l => rho (u j) (u l)) e,rho_symm (u j) (u i)]

theorem replace (u : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    pairs (Function.update u i x) = (∏ j ∈ univ.erase i, rho x (u j))^2 * omitted u i := by
  rw [remove _ i,Function.update_self]
  have a (j : Fin n) (e : j ∈ univ.erase i) := Function.update_of_ne (mem_erase.mp e).1 x u
  congr 1
  · congr 1
    exact prod_congr rfl fun j hj => by rw [a j hj]
  · unfold omitted
    refine prod_congr rfl fun j hj => prod_congr rfl fun l hl => ?_
    rw [a j hj,Function.update_of_ne (mem_erase.mp hl).1]

theorem maximal (n : ℕ) (p : 0 < r) (q : r < 1) :
    ∃ u : Fin n → ℝ, (∀ i, u i ∈ Set.Icc 0 r) ∧ 0 < pairs u ∧
      ∀ v : Fin n → ℝ, (∀ i, v i ∈ Set.Icc 0 r) → pairs v ≤ pairs u := by
  let S := Set.univ.pi (fun _ : Fin n => Set.Icc 0 r)
  have c : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have d : ContinuousOn (fun u : Fin n → ℝ => pairs u) S := by
    unfold pairs
    refine continuousOn_finset_prod _ fun i _ => continuousOn_finset_prod _ fun j _ => ?_
    exact rho_continuous q (continuous_apply i).continuousOn (continuous_apply j).continuousOn
      (fun _ h => Set.mem_univ_pi.mp h i) (fun _ h => Set.mem_univ_pi.mp h j)
  let z := r/((n:ℝ)+1)
  have zp : 0 < z := by unfold z;positivity
  let w (i : Fin n) := (i.val:ℝ)*z
  have g : w ∈ S := by
    refine Set.mem_univ_pi.mpr fun i => ⟨mul_nonneg (by positivity) zp.le,?_⟩
    have v : (i.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (by omega : i.val ≤ n+1)
    exact (mul_le_mul_of_nonneg_right v zp.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  have pp : 0 < pairs w := by
    refine prod_pos fun i _ => prod_pos fun j hj => ?_
    apply lt_of_lt_of_le _ (rho_floor q (Set.mem_univ_pi.mp g i) (Set.mem_univ_pi.mp g j))
    apply abs_pos.mpr
    intro e
    have m : (i.val:ℝ) = j.val := mul_right_cancel₀ zp.ne' (sub_eq_zero.mp e)
    exact (mem_erase.mp hj).1 (Fin.ext (by exact_mod_cast m.symm))
  obtain ⟨u,e,m⟩ := c.exists_isMaxOn ⟨w,g⟩ d
  exact ⟨u,Set.mem_univ_pi.mp e,pp.trans_le (m g),fun _ h => m (Set.mem_univ_pi.mpr h)⟩

theorem fekete (k : ℕ) (p : 0 < r) (q : r < 1) :
    ∃ u : Fin (k+1) → ℝ, (∀ i, u i ∈ Set.Icc 0 r) ∧
      ∀ i, exp (-(k:ℝ)*ratio r) ≤ ∏ j ∈ univ.erase i, rho (u i) (u j) := by
  obtain ⟨u,h,g,b⟩ := maximal (k+1) p q
  refine ⟨u,h,fun i => ?_⟩
  let T := univ.erase i
  let e : ↥T ≃ Fin k := Fintype.equivFinOfCardEq (by simp [T])
  obtain ⟨x,hx,y⟩ := any_nodes p q (u := fun j => u (e.symm j).val) (fun _ => h _)
  have a : ∏ j, rho x (u (e.symm j).val) = ∏ j ∈ T, rho x (u j) := by
    rw [← prod_coe_sort T (fun j => rho x (u j))]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  rw [a] at y
  have m := b (Function.update u i x) (fun j => by
    by_cases z : j = i
    · rw [z,Function.update_self];exact hx
    · rw [Function.update_of_ne z];exact h j)
  rw [replace,remove u i] at m
  rw [remove u i] at g
  have o : 0 < omitted u i := pos_of_mul_pos_right g (sq_nonneg _)
  apply y.trans
  exact le_of_sq_le_sq (le_of_mul_le_mul_right m o) (prod_nonneg fun _ _ => rho_nn _ _)

#print axioms fekete
end
end Passive.Ray
