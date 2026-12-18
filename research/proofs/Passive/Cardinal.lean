import Passive.Prefix
import Passive.Exchange
import Mathlib.LinearAlgebra.Lagrange

namespace Passive.Nodes
noncomputable section
open Leak Finset Polynomial Real
variable {n k m : ℕ} {U : ℝ}

def nodes (s : Fin k → ℝ) (q : Fin m → ℂ) : Fin k ⊕ Fin m → ℂ :=
  Sum.elim (fun i => -(s i : ℂ)) q

def cardP {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (i : ι) :=
  Lagrange.basis univ v i

theorem interpolation {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℂ}
    (hv : Function.Injective v) {l : ℕ} (hl : l < Fintype.card ι) (z : ℂ) :
    z^l = ∑ i, (v i)^l * (cardP v i).eval z := by
  have g := Lagrange.eq_interpolate (s := univ) (f := (X:ℂ[X])^l) hv.injOn
    (by rw [degree_X_pow,card_univ]; exact_mod_cast hl)
  have e := congrArg (eval z) g
  simpa only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,eval_pow,
    eval_X,cardP] using e

def synthesis (n : ℕ) (s : Fin k → ℝ) : V k →ₗ[ℝ] V n where
  toFun a i := ∑ j, (-s j)^i.val * a j
  map_add' a b := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c a := by
    ext
    simp [mul_sum,mul_left_comm]

def remainder (n : ℕ) (z w : ℂ) : V n := fun l => (z^l.val * w).re

theorem rem_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ U) (n : ℕ) :
    len (remainder n z w) ≤ √(n:ℝ)*U := by
  have h := (norm_nonneg w).trans hw
  rw [← sq_le_sq₀ (pos _) (by positivity),sq,mul_pow,sq_sqrt (by positivity)]
  have p (l : Fin n) : (remainder n z w l)^2 ≤ U^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_pow,hz,one_pow,one_mul]
    exact hw
  simpa [E] using sum_le_sum (s := univ) (fun l _ => p l)

theorem spans {s : Fin k → ℝ} {q : Fin m → ℂ} (hn : n = k+m)
    (hv : Function.Injective (nodes s q)) (t : ℝ) :
    Long.powers n t - synthesis n s
      (fun i => ((cardP (nodes s q) (.inl i)).eval (-(t:ℂ))).re) =
      ∑ j, remainder n (q j) ((cardP (nodes s q) (.inr j)).eval (-(t:ℂ))) := by
  funext l
  have e := interpolation hv (l := l.val) (by simp [← hn]) (-(t:ℂ))
  rw [Fintype.sum_sum_type] at e
  have g := congrArg Complex.re e
  rw [Complex.add_re,Complex.re_sum,Complex.re_sum] at g
  simp only [nodes,Sum.elim_inl,Sum.elim_inr,← Complex.ofReal_neg,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.re_ofReal_mul] at g
  rw [Pi.sub_apply,sub_eq_iff_eq_add',Finset.sum_apply]
  simp only [Complex.ofReal_neg] at g
  exact g

theorem upper {s : Fin k → ℝ} {q : Fin m → ℂ} (hn : n = k+m)
    (hv : Function.Injective (nodes s q)) (unit : ∀ i, ‖q i‖ = 1)
    (t : ℝ) (h : ∀ j, ‖(cardP (nodes s q) (.inr j)).eval (-(t:ℂ))‖ ≤ U) :
    ∃ a, len (Long.powers n t - synthesis n s a) ≤ m*(√(n:ℝ)*U) := by
  refine ⟨fun i => ((cardP (nodes s q) (.inl i)).eval (-(t:ℂ))).re,?_⟩
  rw [spans hn hv t]
  apply (len_sum _).trans
  simpa using sum_le_sum (s := univ) (fun j _ => rem_bound (unit j) (h j) n)

#print axioms spans
#print axioms upper
end
end Passive.Nodes
