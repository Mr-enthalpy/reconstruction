import Passive.OvalLong

namespace Passive.Ellipse.Segment
noncomputable section
open Sensor Real Principal Leak Oval Finset
variable {e : ℝ} (I : Segment e) {n m d k : ℕ}

def traceVec (n : ℕ) (s : I.X) := coords n (rays n e s.val)
def traceWidth (k n : ℕ) := width k (I.traceVec n)

theorem ray_norm (hn : 0 < n) (s : I.X) :
    1 ≤ ‖rays n e s‖ ∧ ‖rays n e s‖ ≤ 4 := by
  constructor
  · have h := PiLp.norm_apply_le (rays n e s) ⟨0,hn⟩
    norm_num [Oval.entry,Oval.scale,Oval.mass,P,show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h
    exact h
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i : Fin n, 2^2 * ((1/2:ℝ)^i.val)^2 := by
        apply sum_le_sum
        intro i _
        rw [← mul_pow,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (entry_bound (I.range s.property) i) _
      _ ≤ _ := by rw [← mul_sum]; linarith [finite_tail n]

theorem width_bounds (hk : k < d+2) :
    √(Oval.spectrum d I.ab e k)/4 ≤ I.traceWidth k (d+2) ∧
    I.traceWidth k (d+2) ≤ √(2*((d+2:ℕ):ℝ)-1)*√(Oval.spectrum d I.ab e k) := by
  let A := model (d+2) I.ab e
  have j := A.scaled hk (fun t => ‖A.P t‖) zero_lt_one
    (by norm_num : (0:ℝ) < 4) (fun t => I.ray_norm (by omega) t)
  rw [relative,div_one] at j
  rw [at_index hk]
  exact j

theorem width_nn (k n : ℕ) : 0 ≤ I.traceWidth k n :=
  le_csInf ⟨1,Leak.feasible _ _⟩ fun _ p => p.1

theorem width_cut (hn : 0 < n) (h : n ≤ m) (k : ℕ) :
    I.traceWidth k n ≤ 4*I.traceWidth k m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  apply fit_inf (by norm_num : (0:ℝ) < 4)
  rintro r ⟨hr,A,hA⟩
  refine below ⟨by positivity,(Long.cut n l).comp A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := hA t
  refine ⟨v,?_⟩
  have j : Long.cut n l (I.traceVec (n+l) t) = I.traceVec n t := by
    unfold traceVec
    rw [← ray_head n l e]
    simp [headMap]
  rw [LinearMap.comp_apply,← j,← map_sub]
  refine (Long.cut_le _).trans (hv.trans ?_)
  rw [j,mul_comm 4,mul_assoc,traceVec,traceVec,norm_coords,norm_coords]
  exact mul_le_mul_of_nonneg_left (by linarith [(I.ray_norm hn t).1,
    (I.ray_norm (show 0 < n+l by omega) t).2]) hr

theorem width_extend (hn : 0 < n) (h : n ≤ m) (k : ℕ) :
    I.traceWidth k m ≤ I.traceWidth k n + 4*(1/2:ℝ)^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← sub_le_iff_le_add,← one_mul (I.traceWidth k n)]
  apply fit_inf zero_lt_one
  rintro r ⟨hr,A,hA⟩
  rw [one_mul,sub_le_iff_le_add]
  refine below ⟨by positivity,(Long.pad n l).comp A,?_⟩
  intro t
  obtain ⟨v,hv⟩ := hA t
  refine ⟨v,?_⟩
  have u := tri (Long.pad n l (I.traceVec n t - A v))
    (I.traceVec (n+l) t - Long.pad n l (I.traceVec n t))
  rw [Long.padded,map_sub,show Long.pad n l (I.traceVec n t) - Long.pad n l (A v) +
    (I.traceVec (n+l) t - Long.pad n l (I.traceVec n t)) =
      I.traceVec (n+l) t - Long.pad n l (A v) by abel] at u
  rw [LinearMap.comp_apply,add_mul]
  refine u.trans (add_le_add (hv.trans (mul_le_mul_of_nonneg_left ?_ hr)) ?_)
  · rw [traceVec,traceVec,norm_coords,norm_coords,← ray_head n l e t.val]
    exact head_norm _
  · have j := tail_bound (I.range t.property) n l
    rw [← norm_coords,map_sub,appendMap] at j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at j
    exact j.trans (le_mul_of_one_le_right (by positivity)
      (by rw [traceVec,norm_coords]; exact (I.ray_norm (by omega) t).1))

#print axioms width_bounds
#print axioms width_cut
#print axioms width_extend
end
end Passive.Ellipse.Segment
