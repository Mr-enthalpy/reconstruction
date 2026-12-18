import Passive.Sheet

/-! Test the three known response columns separately, once per selected
probe and nominal state. No division by a small parameter difference. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak Coherent
variable {Θ : Type} {d n k : ℕ} {a b τ L ε R δ s t : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

variable {P : Sheet Θ d n a b} {m : ℕ}

def ideal (s t : ℝ) (m : ℕ) (i : Fin 3) (A B H : ℝ) :=
  let y := fun j : ℕ => kernel (if j = 0 then 1 else j-1)
  if i = 0 then 5/4*first s B H kernel m
  else if i = 1 then 5/4*first t B H kernel m
  else 5/4*first s B H kernel m + 1/4*second s A B H y m

theorem components (i : Fin 3) (A B H : ℝ) :
    ideal s t m i A B H = A*ideal s t m i 1 0 0 + B*ideal s t m i 0 1 0 +
      H*ideal s t m i 0 0 1 := by
  simp only [ideal,first,second]
  split_ifs <;> ring

def Checks (P : Sheet Θ d n a b) (N : Ratios a b → Space n)
    (s t : ℝ) (m : ℕ) (i : Fin 3) :=
  ∃ (u : Ratios a b) (x : Space d) (c : ℝ),
    (∀ j, 0 ≤ x j) ∧ ‖x‖ ≤ 2 ∧ |c| ≤ 2 ∧
    |ideal s t m i 1 0 0 - c*inner ℝ (N u) (P.U u x)| ≤ (t-s)/576 ∧
    |ideal s t m i 0 1 0 - c*inner ℝ (N u) (P.V u x)| ≤ (t-s)/576 ∧
    |ideal s t m i 0 0 1 - c*inner ℝ (N u) (P.W u x)| ≤ (t-s)/576

theorem response (rep : Represents P C L) {N : Ratios a b → Space n}
    {Δ : ℝ} (vis : Visible C N Δ) (hΔ : 0 ≤ Δ) {i : Fin 3}
    (test : Checks P N s t m i) (μ ν : Θ) :
    let A := P.α μ-P.α ν
    let Q := P.q μ-P.q ν
    |ideal s t m i A (P.l*A-P.κ*Q) (P.r*Q)| ≤
      16*Δ+(t-s)*P.distance μ ν/192 := by
  obtain ⟨u,x,c,hx,hn,hc,e₁,e₂,e₃⟩ := test
  let A := P.α μ-P.α ν
  let Q := P.q μ-P.q ν
  let B := P.l*A-P.κ*Q
  let H := P.r*Q
  let F (w : Θ) := c*((1+P.α w)*inner ℝ (N u) ((C w).op u x))
  have small (w : Θ) : |F w| ≤ 8*Δ := by
    obtain ⟨lo,hi⟩ := rep.scale w
    have p := (vis w u x hx).trans (mul_le_mul_of_nonneg_left hn hΔ)
    have q := mul_le_mul hi p (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    unfold F
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1+P.α w)]
    linarith [mul_le_mul hc q (mul_nonneg (by linarith) (abs_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)]
  have pair := congrArg (fun y => inner ℝ (N u) y) (difference rep μ ν u x)
  change inner ℝ (N u) (_ - _) = inner ℝ (N u) (A • P.U u x + B • P.V u x +
    H • P.W u x) at pair
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right] at pair
  have err {v z : ℝ} (hv : |v| ≤ P.distance μ ν) (hz : |z| ≤ (t-s)/576) :
      |v*z| ≤ P.distance μ ν*((t-s)/576) := by
    rw [abs_mul]
    exact mul_le_mul hv hz (abs_nonneg _) ((abs_nonneg _).trans hv)
  have aa : |A| ≤ P.distance μ ν := le_max_left _ _
  have bb : |B| ≤ P.distance μ ν := (le_max_left _ _).trans (le_max_right _ _)
  have hh : |H| ≤ P.distance μ ν := (le_max_right _ _).trans (le_max_right _ _)
  have ea := abs_le.mp (err aa e₁)
  have eb := abs_le.mp (err bb e₂)
  have eh := abs_le.mp (err hh e₃)
  have f := abs_le.mp (small μ)
  have g := abs_le.mp (small ν)
  unfold F at f g
  change |ideal s t m i A B H| ≤ _
  rw [components]
  have eq := congrArg (fun v : ℝ => c*v) pair
  dsimp only at eq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Separates (P : Sheet Θ d n a b) (s t : ℝ) (m : ℕ) (i j : Fin 3) :=
  ∀ A Q, let B := P.l*A-P.κ*Q
         let H := P.r*Q
         (t-s)*size A B H ≤ 48*(|ideal s t m i A B H|+|ideal s t m j A B H|)

theorem choose_indices (P : Sheet Θ d n a b) (hs : 0 ≤ s) (h : s < t)
    (ht : t ≤ 1/4) (m : ℕ) : ∃ i j, Separates P s t m i j :=
  two_probes hs h ht P.l P.κ P.r kernel_box (by simp [kernel]) kernel_second m

theorem probes_control (rep : Represents P C L) {N : Ratios a b → Space n}
    {Δ : ℝ} (vis : Visible C N Δ) (hΔ : 0 ≤ Δ) (tight : Diameter P.distance δ)
    (h : s < t) {i j : Fin 3} (sep : Separates P s t m i j)
    (hi : Checks P N s t m i) (hj : Checks P N s t m j) : (t-s)*δ ≤ 3072*Δ := by
  rw [mul_comm,← le_div_iff₀ (sub_pos.mpr h)]
  apply tight.2
  intro μ ν
  rw [le_div_iff₀ (sub_pos.mpr h)]
  let A := P.α μ-P.α ν
  let Q := P.q μ-P.q ν
  let F := fun z => |ideal s t m z A (P.l*A-P.κ*Q) (P.r*Q)|
  have bound : (t-s)*P.distance μ ν ≤ 48*(F i+F j) := sep A Q
  have p : F i ≤ 16*Δ+(t-s)*P.distance μ ν/192 := response rep vis hΔ hi μ ν
  have q : F j ≤ 16*Δ+(t-s)*P.distance μ ν/192 := response rep vis hΔ hj μ ν
  linarith

#print axioms choose_indices
#print axioms response
#print axioms probes_control
end
end Passive.Sensor
