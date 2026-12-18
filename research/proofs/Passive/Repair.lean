import Passive.Transfer

/-! Nonnegative collision repair by a backward recursion, without a fixed point. -/
namespace Passive.Repair
open Core Satellite
noncomputable section

abbrev Vec := ℕ → ℝ
def plus (x : ℝ) := max x 0

theorem parts (x : ℝ) :
    0 ≤ plus x ∧ plus x ≤ |x| ∧ plus x - plus (-x) = x := by
  unfold plus
  rcases le_total 0 x with a|a
  · rw [max_eq_left a, max_eq_right (by linarith : -x ≤ 0), abs_of_nonneg a]
    exact ⟨a,le_rfl,by ring⟩
  · rw [max_eq_right a, max_eq_left (by linarith : 0 ≤ -x), abs_of_nonpos a]
    exact ⟨le_rfl,by linarith,by ring⟩

def step (v δ x : ℝ) := v*x + δ*plus x

def solve (d : ℕ) (v η δ : ℝ) (w : Vec) (j : ℕ) : ℝ :=
  if j < d then
    w (j+1) - step v δ (solve d v η δ w (j+1)) - η*solve d v η δ w (j+2)
  else 0
termination_by d-j

def Dark (d : ℕ) (x : Vec) := ∀ i ≥ d, x i = 0
def Tail (v η δ : ℝ) (w h : Vec) :=
  ∀ j, h j + step v δ (h (j+1)) + η*h (j+2) = w (j+1)

variable {d : ℕ} {v η δ : ℝ} {w h : Vec}

theorem solve_spec (hw : Dark (d+1) w) (v η δ : ℝ) :
    Dark d (solve d v η δ w) ∧ Tail v η δ w (solve d v η δ w) := by
  have dark : Dark d (solve d v η δ w) := by
    intro i hi
    rw [solve,if_neg (by omega)]
  refine ⟨dark,?_⟩
  intro j
  by_cases hj : j < d
  · rw [solve, if_pos hj]; ring
  · rw [dark j (by omega), dark (j+1) (by omega), dark (j+2) (by omega),
        hw (j+1) (by omega)]
    simp [step,plus]

theorem shift_energy (x : Vec) (d : ℕ) :
    energy (fun i => x (i+1)) d ≤ energy x (d+1) := by
  linarith [(total x d).2, mul_self_nonneg (x 0)]

theorem pad {x : Vec} (hx : Dark d x) : energy x (d+1) = energy x d := by
  rw [energy,hx d le_rfl,mul_zero,add_zero]

theorem scalar_sq {c x k : ℝ} (h : |c| ≤ k) :
    c*x*(c*x) ≤ k*k*(x*x) := by
  have a : c*c ≤ k*k := by nlinarith [abs_nonneg c,sq_abs c]
  linarith [mul_le_mul_of_nonneg_right a (mul_self_nonneg x)]

theorem step_sq (hv : 0 ≤ v) (hd : 0 ≤ δ) (hi : v+δ ≤ 1/3) (x : ℝ) :
    step v δ x * step v δ x ≤ 1/9 * (x*x) := by
  unfold step plus
  rcases le_total 0 x with a|a
  · rw [max_eq_left a,← add_mul]
    have k : |v+δ| ≤ 1/3 := by rw [abs_of_nonneg (by linarith)];exact hi
    linarith [scalar_sq (x := x) k]
  · rw [max_eq_right a,mul_zero,add_zero]
    have k : |v| ≤ 1/3 := by rw [abs_of_nonneg hv];linarith
    linarith [scalar_sq (x := x) k]

theorem tail_energy (hv : 0 ≤ v) (hd : 0 ≤ δ) (hi : v+δ ≤ 1/3)
    (he : |η| ≤ 1/64) (ht : Tail v η δ w h) (n : ℕ) :
    energy h n ≤ 3*energy (fun i => w (i+1)) n +
      (1/3)*energy (fun i => h (i+1)) n + (3/4096)*energy (fun i => h (i+2)) n := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have a := three (w (n+1)) (step v δ (h (n+1))) (-(η*h (n+2)))
    rw [show w (n+1)-step v δ (h (n+1))+ -(η*h (n+2)) = h n by linarith [ht n]] at a
    simp only [energy]
    linarith [step_sq hv hd hi (h (n+1)), scalar_sq (x := h (n+2)) he]

theorem bounded (hv : 0 ≤ v) (hd : 0 ≤ δ) (hi : v+δ ≤ 1/3)
    (he : |η| ≤ 1/64) (ht : Tail v η δ w h) (dark : Dark d h)
    (hw : energy w (d+1) ≤ 512) : energy h d ≤ 4096 := by
  have shift := shift_energy h d
  have twice := shift_energy (fun i => h (i+1)) d
  have shift' := shift_energy h (d+1)
  have dz : Dark (d+1) h := fun i hi => dark i (by omega)
  rw [pad dark] at shift
  rw [pad dz, pad dark] at shift'
  linarith [tail_energy hv hd hi he ht d, shift_energy w d]

#print axioms solve_spec
#print axioms bounded
end
end Passive.Repair
