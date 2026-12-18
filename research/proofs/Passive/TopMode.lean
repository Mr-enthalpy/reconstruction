import Passive.Cosine
import Passive.Boundary

/-! The triangular coefficient of the passive recurrence is independent
of satellite power. No assumption of eigenvalue positivity. -/
namespace Passive.Cosine
noncomputable section
open Real Boundary
variable {n j : ℕ} {f : ℝ → ℝ}

def moment (i : ℕ) (f : ℝ → ℝ) := avg (fun θ => wave i θ * f θ)

theorem moment_add (i : ℕ) {g : ℝ → ℝ} (h : Continuous f) (q : Continuous g) :
    moment i (fun θ => f θ+g θ) = moment i f + moment i g := by
  unfold moment
  simp_rw [mul_add]
  exact avg_add ((show Continuous (wave i) by unfold wave; fun_prop).mul h)
    ((show Continuous (wave i) by unfold wave; fun_prop).mul q)

theorem moment_mul (i : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    moment i (fun θ => a*f θ) = a*moment i f := by
  unfold moment
  simp_rw [mul_left_comm (wave i _) a]
  exact avg_mul _ _

theorem vanish (s : Series n f) (h : n ≤ j) : moment j f = 0 := by
  induction s with
  | zero => simp [moment]
  | basis i hi => rw [moment,orthogonal,if_neg (by omega)]
  | add f g u v => rw [moment_add j f.cont g.cont,u,v,add_zero]
  | mul a _ e => rw [moment_mul,e,mul_zero]

theorem leading (s : Series (n+1) f) (a b : ℝ) :
    moment (n+1) (fun θ => (a+b*cos θ)*f θ) = (b/2)*moment n f := by
  have rel : moment (n+1) (fun θ => cos θ*f θ) =
      (1/2)*(moment n f + moment (n+2) f) := by
    have e : (fun θ => wave (n+1) θ * (cos θ*f θ)) =
        fun θ => (1/2:ℝ)*(wave n θ*f θ+wave (n+2) θ*f θ) := by
      funext θ
      unfold wave
      push_cast
      rw [show (n:ℝ)*θ = ((n:ℝ)+1)*θ-θ by ring,
        show ((n:ℝ)+2)*θ = ((n:ℝ)+1)*θ+θ by ring,cos_add,cos_sub]
      ring
    have hf := s.cont
    unfold moment
    rw [e,avg_mul,avg_add (by unfold wave; fun_prop) (by unfold wave; fun_prop)]
  have hf := s.cont
  simp_rw [add_mul,mul_assoc]
  rw [moment_add _ (by fun_prop) (by fun_prop),moment_mul,moment_mul,vanish s le_rfl,
    rel,vanish (j := n+2) s (by omega)]
  ring

theorem recurrence (η a b : ℝ) (j : ℕ) :
    Series j (fun θ => p η (a+b*cos θ) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact .zero
    | 1 => simpa only [p, pow_zero] using powers a b 0
    | j+2 =>
      simp_rw [p,sub_eq_add_neg,← neg_mul]
      exact .add ((ih (j+1) (by omega)).affine a b)
        (.mul _ ((ih j (by omega)).mono (by omega)))

theorem top (η a b : ℝ) (j : ℕ) :
    moment j (fun θ => p η (a+b*cos θ) (j+1)) = (b/2)^j := by
  induction j with
  | zero => simp [moment,wave,p]
  | succ j ih =>
    have h := recurrence η a b j
    have g := recurrence η a b (j+1)
    have c := (g.affine a b).cont
    have e := (Series.mul (-η) h).cont
    simp_rw [p,sub_eq_add_neg,← neg_mul]
    rw [moment_add _ c e, leading g, moment_mul, vanish h (by omega),ih,pow_succ']
    ring

#print axioms recurrence
#print axioms top
end
end Passive.Cosine
