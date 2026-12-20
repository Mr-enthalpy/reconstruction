import Passive.Toeplitz.ToeplitzSpin

namespace Passive.Toeplitz
noncomputable section
open Real Arc
variable {u v : ℂ} {x y : ℝ}

def cis (t : ℝ) := Complex.exp (t*Complex.I)

theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := by simp [cis,Complex.norm_exp]

theorem cis_add (s t : ℝ) : cis (s+t) = cis s*cis t := by
  rw [cis,Complex.ofReal_add,add_mul,Complex.exp_add];rfl

theorem cis_lower (h : |x-y| ≤ 1/2) : |x-y| ≤ 2*‖cis x-cis y‖ := by
  let z : ℂ := ((x-y:ℝ):ℂ)*Complex.I
  have e : ‖z‖ = |x-y| := by unfold z;rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have t := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rw [e];linarith)
  rw [show cis x-cis y = (Complex.exp z-1)*cis y by
    rw [sub_one_mul,show Complex.exp z = cis (x-y) from rfl,← cis_add,sub_add_cancel],
    norm_mul,cis_norm,mul_one,← e]
  rw [← e] at h
  have l := norm_le_norm_sub_add z (Complex.exp z-1)
  rw [norm_sub_rev] at l
  nlinarith [norm_nonneg z]

theorem angular_gap (a : u = (‖u‖:ℂ)*cis x) (b : v = (‖v‖:ℂ)*cis y) :
    ‖u‖*‖cis x-cis y‖ ≤ 2*‖u-v‖ := by
  have g := norm_sub_le_norm_sub_add_norm_sub u v ((‖u‖:ℂ)*cis y)
  have e : ‖v-(‖u‖:ℂ)*cis y‖ = |‖v‖-‖u‖| := by
    conv_lhs => arg 1;lhs;rw [b]
    rw [← sub_mul,norm_mul,cis_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [e,norm_sub_rev u v] at g
  have t : ‖u-(‖u‖:ℂ)*cis y‖ = ‖u‖*‖cis x-cis y‖ := by
    conv_lhs => arg 1;lhs;rw [a]
    rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (norm_nonneg _)]
  rw [t] at g
  rw [norm_sub_rev u v]
  linarith [abs_norm_sub_norm_le v u]

def arc (u v : ℂ) (s : ℝ) :=
  let z := u+(s:ℂ)*(v-u)
  z / (‖z‖:ℂ)

theorem short_arc (p : ‖u‖ = 1) (q : ‖v‖ = 1) (r : ‖u-v‖ < 1) :
    arc u v 0 = u ∧ arc u v 1 = v ∧ ContinuousOn (arc u v) (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖arc u v s‖ = 1 ∧ ‖u-arc u v s‖ ≤ 2*‖u-v‖ := by
  let z (s : ℝ) := u+(s:ℂ)*(v-u)
  have b (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : ‖z s-u‖ ≤ ‖u-v‖ := by
    rw [show z s-u = (s:ℂ)*(v-u) by unfold z;ring,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg h.1,norm_sub_rev v u]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have n (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : (‖z s‖:ℂ) ≠ 0 := by
    have j := norm_le_norm_sub_add u (z s)
    rw [p,norm_sub_rev] at j
    exact_mod_cast (show ‖z s‖ ≠ 0 by linarith [b s h])
  have c : Continuous z := by unfold z;fun_prop
  refine ⟨by simp [arc,p],by simp [arc,q],c.continuousOn.div
    (Complex.continuous_ofReal.comp c.norm).continuousOn n,fun s h => ?_⟩
  have nz : ‖z s‖ ≠ 0 := by exact_mod_cast n s h
  have i : ‖arc u v s‖ = 1 := by
    change ‖z s / (‖z s‖:ℂ)‖ = 1
    rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self nz]
  refine ⟨i,?_⟩
  have e : ‖z s-arc u v s‖ = |‖z s‖-‖u‖| := by
    have t : (‖z s‖:ℂ)*arc u v s = z s := mul_div_cancel₀ _ (n s h)
    conv_lhs => arg 1;lhs;rw [← t]
    rw [← sub_one_mul,norm_mul,i,mul_one,p,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  have g := norm_sub_le_norm_sub_add_norm_sub u (z s) (arc u v s)
  rw [norm_sub_rev u (z s),e] at g
  linarith [abs_norm_sub_norm_le (z s) u,b s h]

#print axioms angular_gap
#print axioms short_arc
end
end Passive.Toeplitz
