import Passive.Wedge

namespace Passive.Leak
noncomputable section
open Finset Boundary
variable {n : ℕ}
def idx (j i : Fin n) : Fin n := ⟨i.val - j.val - 1,by omega⟩
def upperPart (η : ℝ) (x : V n) (j i : Fin n) :=
  if j < i then η^j.val * x (idx j i) else 0
def entry (η : ℝ) (x : V n) (j i : Fin n) :=
  upperPart η x j i - upperPart η x i j
def W (η : ℝ) (b x : V n) : V n := fun j => ∑ i, entry η x j i * b i
def T (η : ℝ) (b : V n) : V n →ₗ[ℝ] V n where
  toFun x := x + η • W η b x
  map_add' x y := by
    funext j
    have aux (i : Fin n) : entry η (x+y) j i*b i = entry η x j i*b i + entry η y j i*b i := by
      unfold entry upperPart
      simp only [Pi.add_apply]
      split_ifs <;> ring
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,W,aux,sum_add_distrib]
    ring
  map_smul' a x := by
    funext j
    have aux (i : Fin n) : entry η (a • x) j i*b i = a*(entry η x j i*b i) := by
      unfold entry upperPart
      simp only [Pi.smul_apply,smul_eq_mul]
      split_ifs <;> ring
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,W,aux,← mul_sum,RingHom.id_apply]
    ring

def ray (n : ℕ) (η z : ℝ) : V n := fun j => p η z (j.val+1)
def prev (n : ℕ) (η z : ℝ) : V n := fun j => p η z j.val

theorem ray_entry (η z : ℝ) (j i : Fin n) :
    entry η (ray n η z) j i = minor η z i.val j.val := by
  unfold entry upperPart ray idx
  rcases lt_trichotomy j i with h|h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),sub_zero]
    exact (show minor η z i.val j.val = _ by
      simpa only [show i.val-j.val-1+1+j.val = i.val by omega] using
        lower η z (i.val-j.val-1+1) j.val).symm
  · subst i; simp [minor]; ring
  · rw [if_neg (not_lt.mpr h.le),if_pos h,zero_sub]
    exact (show minor η z i.val j.val = _ by
      simpa only [show j.val-i.val-1+1+i.val = j.val by omega] using
        upper η z i.val (j.val-i.val-1+1)).symm

theorem transform (η z : ℝ) (b : V n) (j : Fin n) :
    T η b (ray n η z) j =
    mix η z (dot (prev n η z) b) (dot (ray n η z) b) j.val := by
  change ray n η z j + η * (∑ i, entry η (ray n η z) j i * b i) = _
  have aux (i : Fin n) : entry η (ray n η z) j i * b i =
      prev n η z i*b i*ray n η z j - ray n η z i*b i*prev n η z j := by
    rw [ray_entry]; unfold minor ray prev; ring
  simp only [aux,sum_sub_distrib,← sum_mul,mix,dot,prev,ray]
  ring

theorem row (η : ℝ) (x : V n) (j : Fin n) :
    ∑ i, upperPart η x j i ^ 2 ≤ (η^2)^j.val * E x := by
  let S := univ.filter (fun i : Fin n => j < i)
  have inj : Set.InjOn (idx j) ↑S := by
    intro i hi k hk eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hk).2
    have e : i.val-j.val-1=k.val-j.val-1 := congrArg Fin.val eq
    exact Fin.ext (by omega)
  have e : ∑ i ∈ S, (x (idx j i))^2 ≤ E x := by
    rw [← sum_image (f := fun i => (x i)^2) inj]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  calc
    _ = (η^2)^j.val * ∑ i ∈ S, (x (idx j i))^2 := by
      unfold S
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold upperPart
      split
      · rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j.val 2]
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

theorem series (η : ℝ) (n : ℕ) :
    (1-η^2)*(∑ j : Fin n, (η^2)^j.val) = 1-(η^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,mul_add]
    change (1-η^2)*(∑ j : Fin n, (η^2)^j.val) + (1-η^2)*(η^2)^n = _
    rw [ih,pow_succ]
    ring

/-- No absolute summability of the boundary column is needed. -/
theorem uniform (η : ℝ) (b x : V n) (hs : η^2 ≤ 1) :
    (1-η^2)*E (W η b x) ≤ (1-(η^2)^n)*E x*E b := by
  have h : E (W η b x) ≤ area (upperPart η x) * E b :=
    skew_bound _ _ _ (fun j i h => if_neg h) (fun _ => rfl)
  have a : area (upperPart η x) ≤ (∑ j : Fin n, (η^2)^j.val)*E x := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => row η x j
  calc
    _ ≤ (1-η^2)*(((∑ j : Fin n, (η^2)^j.val)*E x)*E b) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right a (en b))) (by linarith)
    _ = _ := by rw [← mul_assoc,← mul_assoc,series]

#print axioms transform
#print axioms uniform
end
end Passive.Leak
