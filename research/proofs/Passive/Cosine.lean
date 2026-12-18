import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real cosine polynomials under the uniform angle measure. -/
namespace Passive.Cosine
noncomputable section
open Real Finset
variable {n m : ℕ} {f g : ℝ → ℝ}

def wave (j : ℕ) (θ : ℝ) := cos (j * θ)
def avg (f : ℝ → ℝ) := (∫ θ in (0:ℝ)..π, f θ) / π

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg (fun θ => f θ + g θ) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) :
    avg (fun θ => a * f θ) = a * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (F i)) :
    avg (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, avg (F i) := by
  unfold avg
  rw [intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).intervalIntegrable _ _),
    Finset.sum_div]

theorem avg_le (h : Continuous f) (q : Continuous g)
    (p : ∀ θ : ℝ, f θ ≤ g θ) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on pi_pos.le
    (h.intervalIntegrable _ _) (q.intervalIntegrable _ _) (fun θ _ => p θ)) pi_pos.le

@[simp] theorem avg_const (x : ℝ) : avg (fun _ => x) = x := by
  simp [avg,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]

theorem mode (j : ℤ) :
    avg (fun θ => cos (j * θ)) = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · simp [h]
  rw [if_neg h]
  have z := intervalIntegral.mul_integral_comp_mul_left
    (a := 0) (b := π) (f := cos) (j:ℝ)
  rw [integral_cos,mul_zero,sin_int_mul_pi,sin_zero,sub_zero] at z
  unfold avg
  rw [(mul_eq_zero.mp z).resolve_left (by exact_mod_cast h), zero_div]

theorem orthogonal (i j : ℕ) :
    avg (fun θ => wave i θ * wave j θ) =
      if i = j then (if i = 0 then 1 else 1/2) else 0 := by
  have eq : (fun θ => wave i θ * wave j θ) = fun θ =>
      (1/2:ℝ) * (cos ((((i:ℤ)+j:ℤ):ℝ) * θ) + cos ((((i:ℤ)-j:ℤ):ℝ) * θ)) := by
    funext θ
    push_cast
    rw [add_mul,sub_mul,cos_add,cos_sub]
    unfold wave
    ring
  rw [eq,avg_mul,avg_add (by fun_prop) (by fun_prop),mode,mode]
  split_ifs <;> first | omega | norm_num

inductive Series (n : ℕ) : (ℝ → ℝ) → Prop where
  | zero : Series n (fun _ => 0)
  | basis (j : ℕ) (h : j < n) : Series n (wave j)
  | add {f g} : Series n f → Series n g → Series n (fun θ => f θ + g θ)
  | mul (a : ℝ) {f} : Series n f → Series n (fun θ => a * f θ)

theorem Series.cont (p : Series n f) : Continuous f := by
  induction p with
  | basis => unfold wave; fun_prop
  | _ => fun_prop

theorem Series.mono (p : Series n f) (h : n ≤ m) : Series m f := by
  induction p with
  | zero => exact .zero
  | basis j hj => exact .basis j (hj.trans_le h)
  | add _ _ a b => exact .add a b
  | mul c _ a => exact .mul c a

theorem Series.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Series n (F i)) : Series n (fun θ => ∑ i ∈ s, F i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Series.zero (n := n))
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact .add (hf i (mem_insert_self ..)) (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem Series.by_cos (p : Series n f) : Series (n+1) (fun θ => cos θ * f θ) := by
  induction p with
  | zero => simpa using (Series.zero (n := n+1))
  | basis j hj =>
    cases j with
    | zero =>
      convert (Series.basis (n := n+1) 1 (by omega)) using 1
      ext θ
      simp [wave]
    | succ i =>
      have e : (fun θ => cos θ * wave (i+1) θ) =
          fun θ => (1/2:ℝ)*(wave (i+2) θ + wave i θ) := by
        funext θ
        unfold wave
        push_cast
        rw [show ((i:ℝ)+2)*θ = ((i:ℝ)+1)*θ+θ by ring,
          show (i:ℝ)*θ = ((i:ℝ)+1)*θ-θ by ring,cos_add,cos_sub]
        ring
      rw [e]
      exact .mul _ (.add (.basis _ (by omega)) (.basis _ (by omega)))
  | add _ _ a b =>
    simp_rw [mul_add]
    exact .add a b
  | mul c _ a =>
    simp_rw [mul_left_comm (cos _) c]
    exact .mul c a

theorem Series.affine (p : Series n f) (a b : ℝ) :
    Series (n+1) (fun θ => (a+b*cos θ)*f θ) := by
  simp_rw [add_mul,mul_assoc]
  exact .add (.mul a (p.mono (by omega))) (.mul b p.by_cos)

theorem powers (a b : ℝ) (j : ℕ) :
    Series (j+1) (fun θ => (a+b*cos θ)^j) := by
  induction j with
  | zero =>
    convert (Series.basis (n := 1) 0 (by decide)) using 1
    ext θ
    simp [wave]
  | succ j ih =>
    simp_rw [pow_succ']
    exact ih.affine a b

#print axioms orthogonal
#print axioms powers
end
end Passive.Cosine
