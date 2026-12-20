import Passive.Toeplitz.ToeplitzTest

namespace Passive.Toeplitz
noncomputable section
open Polynomial Finset MeasureTheory Arc Real
open scoped ComplexConjugate
variable {d N m n : ℕ} {a : ℂ → ℂ} {B L α : ℝ} {f : ℂ → ℝ}

def flip (x : Ray.Space d) : Ray.Space d := WithLp.toLp 2 (fun i => conj (x i.rev))

theorem signal_flip (x : Ray.Space d) {z : ℂ} (h : ‖z‖ = 1) :
    signal (flip x) z = z^(d-1)*conj (signal x z) := by
  unfold signal
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin d => flip x i*z^i.val),map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change conj (x i.rev.rev)*z^i.rev.val = _
  have e : d-1 = i.rev.val + i.val := by
    change d-1 = d-(i.val+1)+i.val
    omega
  have c : z^i.val*conj (z^i.val) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,h];simp
  rw [Fin.rev_rev,e,pow_add,map_mul]
  linear_combination -(conj (x i)*z^i.rev.val)*c

theorem right_test (x : Ray.Space d) (p : ℂ[X]) (l : N < d)
    (deg : p.natDegree ≤ N) (h : ∀ i : Fin d, i.val < N → x i = 0) :
    ∃ y : Ray.Space d, ∀ z : ℂ, ‖z‖ = 1 → signal y z = conj (p.eval z)*signal x z := by
  have s (i : Fin d) (e : d-N ≤ i.val) : flip x i = 0 := by
    change conj (x i.rev) = 0
    rw [h _ (by change d-(i.val+1) < N;omega),map_zero]
  obtain ⟨y,eq⟩ := left_test (flip x) p l deg s
  refine ⟨flip y,fun z hz => ?_⟩
  rw [signal_flip _ hz,eq,signal_flip _ hz,map_mul,map_mul,starRingEnd_self_apply,
    show z^(d-1)*(conj (p.eval z)*(conj (z^(d-1))*signal x z)) =
      (z^(d-1)*conj (z^(d-1)))*(conj (p.eval z)*signal x z) by ring,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz]
  simp

structure Symbol (a : ℂ → ℂ) (α B L : ℝ) : Prop where
  floor : ∀ z : ℂ, ‖z‖ = 1 → α ≤ ‖a z‖
  angle : ∃ f : ℂ → ℝ, Phase f B L ∧
    ∀ z : ℂ, ‖z‖ = 1 → a z = (‖a z‖:ℂ)*Complex.exp (f z*Complex.I)

def loss (α B : ℝ) (m : ℕ) := exp (B*(m+1)) / (α*(exp (-(B*(m+1)))/4))

theorem loss_pos (a : 0 < α) (B : ℝ) (m : ℕ) : 0 < loss α B m := by
  unfold loss
  positivity

theorem Symbol.ends (s : Symbol a α B L) (p : Regular a) (pos : 0 < α)
    (l : 64*L^2 ≤ (2:ℝ)^m) (h : 24*(B*(m+1))^2+1 ≤ (n:ℝ)) (r : n*2^m < d)
    (x : Ray.Space d) (cut : (∀ i : Fin d, d-n*2^m ≤ i.val → x i = 0) ∨
      (∀ i : Fin d, i.val < n*2^m → x i = 0)) :
    ‖x‖ ≤ loss α B m * ‖op p d d x‖ := by
  obtain ⟨f,g,e⟩ := s.angle
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm ‖x‖]
  rcases cut with left | right
  · obtain ⟨y,t⟩ := left_test x _ r (degree f m n) left
    exact test_bound (b := fun z => (multiplier f m n).eval z) p x y (fun z _ => t z)
      (fun z hz => (g.corrector hz (e z hz) l h).1)
      (fun z hz => (mul_le_mul_of_nonneg_right (s.floor z hz) (by positivity)).trans
        (g.corrector hz (e z hz) l h).2)
  have g' : Phase (fun z => -f z) B L := by
    refine ⟨g.cont.neg,fun z hz => by simpa using g.size z hz,fun z w hz hw => ?_⟩
    rw [neg_sub_neg,abs_sub_comm];exact g.lip _ _ hz hw
  have e' (z : ℂ) (hz : ‖z‖ = 1) :
      conj (a z) = (‖conj (a z)‖:ℂ)*Complex.exp ((-f z:ℝ)*Complex.I) := by
    rw [Complex.norm_conj]
    simpa only [map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg,
      Complex.ofReal_neg,neg_mul] using congrArg (fun w : ℂ => conj w) (e z hz)
  obtain ⟨y,t⟩ := right_test x _ r (degree (fun z => -f z) m n) right
  refine test_bound (b := fun z => conj ((multiplier (fun z => -f z) m n).eval z)) p x y t
    (fun z hz => by rw [Complex.norm_conj];exact (g'.corrector hz (e' z hz) l h).1) ?_
  intro z hz
  have c := (g'.corrector hz (e' z hz) l h).2
  rw [Complex.norm_conj] at c
  rw [starRingEnd_self_apply,← Complex.conj_re,map_mul]
  exact (mul_le_mul_of_nonneg_right (s.floor z hz) (by positivity)).trans c

#print axioms Symbol.ends
end
end Passive.Toeplitz
