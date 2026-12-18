import Passive.FullLimit

namespace Passive.Long
noncomputable section
open Leak Sensor Finset Real
variable {a b t : ℝ} {n m k : ℕ}

def powers (n : ℕ) (t : ℝ) := coords n (geom n t)
def W (a b : ℝ) (k n : ℕ) := width k (fun t : Ratios a b => powers n t.val)

def cut (n m : ℕ) : V (n+m) →ₗ[ℝ] V n where
  toFun x i := x (Fin.castAdd m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pad (n m : ℕ) : V n →ₗ[ℝ] V (n+m) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j; simp
    · intro j; simp
  map_smul' c x := by
    funext i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j; simp
    · intro j; simp

theorem split (x : V (n+m)) :
    E x = E (cut n m x) + ∑ i : Fin m, (x (Fin.natAdd n i))^2 :=
  Fin.sum_univ_add _

theorem cut_le (x : V (n+m)) : len (cut n m x) ≤ len x := by
  unfold len
  rw [split]
  exact sqrt_le_sqrt (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

theorem padded (x : V n) : len (pad n m x) = len x := by
  simp [len,E,pad,Fin.sum_univ_add]

theorem tail (lo : 0 ≤ t) (hi : t ≤ 1/4) (n m : ℕ) :
    len (powers (n+m) t - pad n m (powers n t)) ≤ 2*(1/4:ℝ)^n := by
  have e : E (powers (n+m) t - pad n m (powers n t)) =
      ((-t)^n)^2 * ‖geom m t‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [E,Fin.sum_univ_add,powers,coords,geom,pad,pow_add,mul_pow,← mul_sum,abs_of_nonneg lo,← pow_mul, mul_comm _ 2, pow_mul (-(t)) 2]
  have b := geom_sq lo hi m
  rw [← sq_le_sq₀ (pos _) (by positivity),Leak.sq,e,mul_pow (2:ℝ)]
  have h : ((-t)^n)^2 ≤ ((1/4:ℝ)^n)^2 := by
    rw [← sq_abs ((-t)^n),abs_pow,abs_neg,abs_of_nonneg lo]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ lo hi n) _
  rw [mul_comm (((-t)^n) ^ 2)]
  exact mul_le_mul (by linarith) h (sq_nonneg _) (sq_nonneg _)

theorem bounds (lo : 0 ≤ a) (hi : b ≤ 1/4) (hn : 0 < n) (t : Ratios a b) :
    1 ≤ len (powers n t) ∧ len (powers n t) ≤ 2 := by
  rw [powers,norm_coords]
  have u := geom_sq (lo.trans t.property.1) (t.property.2.trans hi) n
  have v := PiLp.norm_apply_le (geom n t) ⟨0,hn⟩
  exact ⟨by simpa [geom] using v,by nlinarith⟩

theorem mono (lo : 0 ≤ a) (hi : b ≤ 1/4) (hn : 0 < n) (h : n ≤ m) (k : ℕ) :
    W a b k n ≤ 2*W a b k m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  apply fit_inf (by norm_num : (0:ℝ) < 2)
  rintro r ⟨hr,A,hA⟩
  refine below ⟨by positivity,(cut n l).comp A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := hA t
  refine ⟨v,?_⟩
  dsimp only at hv ⊢
  have e : powers n t = cut n l (powers (n+l) t) := rfl
  rw [LinearMap.comp_apply,e,← map_sub]
  refine (cut_le _).trans (hv.trans ?_)
  rw [mul_comm 2,mul_assoc,← e]
  exact mul_le_mul_of_nonneg_left (by linarith [(bounds lo hi hn t).1,
    (bounds lo hi (show 0 < n+l by omega) t).2]) hr

theorem extend (lo : 0 ≤ a) (hi : b ≤ 1/4) (hn : 0 < n) (h : n ≤ m) (k : ℕ) :
    W a b k m ≤ W a b k n + 2*(1/4:ℝ)^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← sub_le_iff_le_add,← one_mul (W a b k n)]
  apply fit_inf zero_lt_one
  rintro r ⟨hr,A,hA⟩
  rw [one_mul,sub_le_iff_le_add]
  refine below ⟨by positivity,(pad n l).comp A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := hA t
  refine ⟨v,?_⟩
  dsimp only at hv ⊢
  have eq : cut n l (powers (n+l) t) = powers n t := rfl
  have u := tri (pad n l (powers n t - A v)) (powers (n+l) t - pad n l (powers n t))
  rw [padded,map_sub,show pad n l (powers n t) - pad n l (A v) +
    (powers (n+l) t - pad n l (powers n t)) = powers (n+l) t - pad n l (A v) by abel] at u
  rw [LinearMap.comp_apply,add_mul]
  refine u.trans (add_le_add (hv.trans (mul_le_mul_of_nonneg_left ?_ hr)) ?_)
  · rw [← eq]
    exact cut_le _
  · exact (tail (lo.trans t.property.1) (t.property.2.trans hi) n l).trans
      (le_mul_of_one_le_right (by positivity) (bounds lo hi (by omega) t).1)

#print axioms mono
#print axioms extend
end
end Passive.Long
