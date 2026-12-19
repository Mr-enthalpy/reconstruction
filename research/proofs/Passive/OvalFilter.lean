import Passive.OvalWidthLimit

namespace Passive.Oval
noncomputable section
open Leak Finset Real Boundary
variable {e s : ℝ} {n : ℕ}

def delay (n : ℕ) : V n →ₗ[ℝ] V n where
  toFun x i := if 2 ≤ i.val then x ⟨i.val-2,by omega⟩ else 0
  map_add' x y := by funext i; simp [ite_add_ite]
  map_smul' a x := by funext i; simp [mul_ite]

theorem delay_le (x : V n) : len (delay n x) ≤ len x := by
  apply sqrt_le_sqrt
  simp only [E,delay,LinearMap.coe_mk,AddHom.coe_mk,ite_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,← sum_filter]
  let f := fun i : Fin n => (⟨i.val-2,by omega⟩ : Fin n)
  let S := univ.filter (fun i : Fin n => 2 ≤ i.val)
  have hi : Set.InjOn f ↑S := by
    intro i a j b t
    simp only [S,mem_coe,mem_filter] at a b
    have h := congrArg Fin.val t
    simp only [f] at h
    exact Fin.ext (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image f)) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi]

def diffMap (n : ℕ) (e : ℝ) : V n →ₗ[ℝ] V n :=
  LinearMap.id + (-e) • delay n

theorem diff_bounds (n : ℕ) (lo : 0 ≤ e) (hi : e ≤ 1/64) :
    Bounds (diffMap n e) (63/64) (65/64) := by
  intro x
  let y := (-e) • delay n x
  have a : len y ≤ 1/64*len x := by
    rw [show y = _ from rfl,Leak.scale,abs_neg,abs_of_nonneg lo]
    exact mul_le_mul hi (delay_le x) (pos _) (by norm_num)
  have b := tri (x+y) (-y)
  rw [add_neg_cancel_right,show len (-y) = len y by simpa using Leak.scale (-1) y] at b
  change 63/64*len x ≤ len (x+y) ∧ len (x+y) ≤ 65/64*len x
  constructor <;> linarith [tri x y]

def factor (e : ℝ) (j : ℕ) := if j = 0 then 1 else scale e j

def traceDiag (n : ℕ) (e : ℝ) : V n →ₗ[ℝ] V n where
  toFun x i := factor e i.val*x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]

theorem factor_bounds (lo : 0 ≤ e) (hi : e ≤ 1/64) (j : ℕ) :
    (1/2:ℝ)^2 ≤ (factor e j)^2 ∧ (factor e j)^2 ≤ 1 := by
  by_cases h : j = 0
  · norm_num [factor,h]
  have z : e^j ≤ 1 := pow_le_one₀ lo (by linarith)
  have a : 1 ≤ mass e j := by simp [mass,h]; positivity
  have b : mass e j ≤ 4 := by
    simp only [mass,if_neg h,add_zero]
    nlinarith [pow_nonneg lo j]
  rw [factor,if_neg h]
  constructor <;> nlinarith [cancel e j,sq_nonneg (scale e j)]

theorem weight_bounds (n : ℕ) (lo : 0 ≤ e) (hi : e ≤ 1/64) :
    Bounds (traceDiag n e) (1/2) 1 := by
  intro x
  rw [one_mul,← sq_le_sq₀ (mul_nonneg (by norm_num) (pos _)) (pos _),
    ← sq_le_sq₀ (pos _) (pos _),mul_pow,Leak.sq,Leak.sq]
  simp only [E,traceDiag,LinearMap.coe_mk,AddHom.coe_mk,mul_pow,mul_sum]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (factor_bounds lo hi i.val).1 (sq_nonneg _),sum_le_sum fun i _ =>
    mul_le_of_le_one_left (sq_nonneg _) (factor_bounds lo hi i.val).2⟩

theorem trace_diff (e s : ℝ) (j : ℕ) :
    (-1:ℝ)^(j+1)*Ellipse.P e s (j+1) =
      p e (-s) (j+2)-e*p e (-s) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Ellipse.P,p]
  | one => norm_num [Ellipse.P,p]; ring
  | more j a b =>
    have r : (-1:ℝ)^(j+2+1)*Ellipse.P e s (j+2+1) =
        -s*((-1:ℝ)^(j+1+1)*Ellipse.P e s (j+1+1)) -
        e*((-1:ℝ)^(j+1)*Ellipse.P e s (j+1)) := by
      rw [Ellipse.P,pow_succ (-1:ℝ) (j+2),pow_succ (-1:ℝ) (j+1)]
      ring
    rw [r,a,b]
    simp only [p]
    ring

theorem filter_ray (n : ℕ) (e s : ℝ) :
    ((traceDiag n e).comp (diffMap n e)) (ray n e (-s)) =
      Sensor.coords n (rays n e s) := by
  funext i
  change factor e i.val * (p e (-s) (i.val+1) + -e * (if 2 ≤ i.val then
    p e (-s) (i.val-2+1) else 0)) = rays n e s i
  rw [Oval.entry]
  generalize i.val = j
  match j with
  | 0 => norm_num [factor,scale,mass,p,Ellipse.P,
      show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  | 1 => simp [factor,Ellipse.P,p]
  | j+2 =>
    rw [trace_diff e s (j+1),factor,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    ring

#print axioms diff_bounds
#print axioms weight_bounds
#print axioms filter_ray
end
end Passive.Oval
