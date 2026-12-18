import Passive.Pixels

/-! A finite nonnegative Toeplitz realization of the singular column.
The kernel depends on the window. No uniform conditioning claim. -/
namespace Passive.Leak
noncomputable section
open Finset Boundary
variable {n : ℕ} {η : ℝ}

def taps (n : ℕ) (η t : ℝ) (j : ℤ) : ℝ :=
  if j = -2 then 1 else if j = 0 then η else if j = n then t else 0

def analysis (n : ℕ) (h : ℤ → ℝ) : V n →ₗ[ℝ] V n where
  toFun v j := dot v (col n h j.val)
  map_add' x y := by funext j; simp [dot,add_mul,sum_add_distrib]
  map_smul' a x := by funext j; simp [dot,mul_assoc,mul_sum]

theorem inside (η t : ℝ) (i j : Fin n) :
    col n (taps n η t) j.val i =
    (if i.val+2 = j.val then (1 : ℝ) else 0) + (if i = j then η else 0) := by
  simp only [col,taps]
  split_ifs <;> first | omega | ring

theorem analyze (η t : ℝ) (v : V n) (j : Fin n) :
    analysis n (taps n η t) v j =
      (if h : 2 ≤ j.val then v ⟨j.val-2,by omega⟩ else 0) + v j*η := by
  change ∑ i, v i * col n (taps n η t) j.val i = _
  simp only [inside,mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true]
  split
  next hj =>
    let k : Fin n := ⟨j.val-2,by omega⟩
    have e (i : Fin n) : i.val+2=j.val ↔ i=k := by simp only [Fin.ext_iff,k]; omega
    simp only [e,sum_ite_eq',mem_univ,if_true,k]
  next hj =>
    have e (i : Fin n) : ¬ i.val+2=j.val := by omega
    simp [e]

theorem dual_exists (n : ℕ) (hη : 0 < η) (t : ℝ) :
    ∃ L : V n →ₗ[ℝ] V n, Dual (taps n η t) L ∧ Function.Injective L := by
  let F := analysis n (taps n η t)
  have inj : Function.Injective F := by
    intro x y h
    funext j
    have eq (i : ℕ) (hi : i < n) : x ⟨i,hi⟩ = y ⟨i,hi⟩ := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        have r := congrFun h ⟨i,hi⟩
        unfold F at r
        rw [analyze,analyze] at r
        split at r
        next a =>
          change 2 ≤ i at a
          rw [ih (i-2) (by omega) (by omega)] at r
          exact mul_right_cancel₀ hη.ne' (add_left_cancel r)
        all_goals exact mul_right_cancel₀ hη.ne' (add_left_cancel r)
    exact eq _ _
  let G := LinearEquiv.ofBijective F ⟨inj,LinearMap.surjective_of_injective inj⟩
  refine ⟨G.symm.toLinearMap,?_,G.symm.injective⟩
  intro v j hj
  have eq : F (G.symm v) = v := G.apply_symm_apply v
  rw [atN,dif_pos hj]
  exact congrFun eq ⟨j,hj⟩

theorem synth (η t : ℝ) (b : V n) (i : Fin n) :
    (∑ j : Fin n, b j • col n (taps n η t) j.val) i = atN b (i.val+2) + b i*η := by
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,inside,mul_add,sum_add_distrib,mul_ite,
    mul_zero,mul_one,sum_ite_eq,mem_univ,if_true,atN]
  split
  next hi =>
    let k : Fin n := ⟨i.val+2,hi⟩
    have e (j : Fin n) : i.val+2=j.val ↔ k=j := by simp only [Fin.ext_iff,k]
    simp only [e,sum_ite_eq,mem_univ,if_true,k]
  next hi =>
    have e (j : Fin n) : ¬ i.val+2=j.val := by omega
    simp [e]

theorem realize {m : ℕ} (hm : 0 < m) (a η : ℝ) :
    Spill (taps (2*m) η (a*(-η)^(m-1)*η)) (a • prev (2*m) η 0) := by
  funext i
  rw [synth]
  have c : col (2*m) (taps (2*m) η (a*(-η)^(m-1)*η)) (-1) i =
      if i.val+1=2*m then a*(-η)^(m-1)*η else 0 := by
    unfold col taps
    split_ifs <;> first | omega | rfl
  rw [c]
  simp only [atN,Pi.smul_apply,smul_eq_mul,prev]
  by_cases h : i.val+2 < 2*m
  · rw [dif_pos h,if_neg (by omega : i.val+1 ≠ 2*m),p]; ring
  rw [dif_neg h]
  by_cases g : i.val+1=2*m
  · rw [if_pos g,show i.val=2*(m-1)+1 by omega,(parity η (m-1)).2,zero_add]
  · rw [if_neg g,show i.val=2*(m-1) by omega,(parity η (m-1)).1]; ring

theorem singular_pixels {C : ℝ} (hη : 0 < η) (hi : η < 1) (hc : 1-η^2 < C) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ (h : ℤ → ℝ) (b : V n), (∀ j, 0 ≤ h j) ∧
    Function.Bijective (analysis n h) ∧ Spill h b ∧ η^2 * E b < C ∧
    ∃ x y : V n, Pixels η 0 h x ∧ Pixels η 0 h y ∧
      ∀ r s : ℝ, r • x + s • y = 0 → r = 0 ∧ s = 0 := by
  obtain ⟨m,hm,⟨k,hk⟩,b,⟨a,ha,eb⟩,f,_,_,g,q⟩ := sharp hη hi hc
  let t := a*(-η)^(m-1)*η
  let h := taps (2*m) η t
  have ht : 0 ≤ t := by
    unfold t
    rw [show m-1 = 2*k+1 by omega,pow_succ,pow_mul,neg_sq]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))) hη.le
  obtain ⟨L,d,inj⟩ := dual_exists (2*m) hη t
  have sur : Function.Surjective (analysis (2*m) h) := by
    intro v
    refine ⟨L v,?_⟩
    funext j
    simpa [atN] using d v j j.isLt
  have hn : 2 ≤ 2*m := by omega
  have sp : Spill h b := by rw [eb]; exact realize hm a η
  refine ⟨2*m,hn,h,b,?_,⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩,sp,f,
    L (ray (2*m) η 0),L (prev (2*m) η 0),?_,?_,?_⟩
  · intro j; unfold h taps; split_ifs <;> linarith
  · rw [pull hn d sp,basis_pair hn]
    exact ⟨1,0,by simp,by simp [B,q]⟩
  · rw [pull hn d sp,basis_pair hn]
    exact ⟨0,1,by simp,by simp [A,g]⟩
  · intro r s eq
    rw [← map_smul L,← map_smul L,← map_add] at eq
    have e := inj (eq.trans (map_zero L).symm)
    have u := congrFun e ⟨0,by omega⟩
    have v := congrFun e ⟨1,by omega⟩
    simp [ray,prev,p] at u v
    exact ⟨u,v⟩

#print axioms singular_pixels
end
end Passive.Leak
