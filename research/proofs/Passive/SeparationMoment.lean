import Passive.Boundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identifying the optical recurrence and an unknown lag-dependent
additive error in an uncentred second moment of normal directions.
Only entries in the n by n acquisition window are ever used. -/
namespace Passive.MomentSplit
noncomputable section
open Boundary Finset
abbrev Table := ℕ → ℕ → ℝ
variable {n : ℕ} {η β : ℝ} {M G F : Table} {T S : ℕ → ℝ}

def diff (M : Table) (i r : ℕ) := M (i+1) (i+1+r) - M i (i+2+r)
def jump (M : Table) (i r : ℕ) := diff M i r - diff M (i+1) r

structure Split (n : ℕ) (M G : Table) (T : ℕ → ℝ) (η : ℝ) : Prop where
  lo : 0 ≤ η
  hi : η < 1
  mass : 0 < G 0 0
  obs : ∀ i r, i+r < n → M i (i+r) = G i (i+r) + T r
  step : ∀ i r, i+2+r < n → diff G i r = η^(i+1)*G 0 r

theorem single (η z : ℝ) (i r : ℕ) :
    diff (fun u v => p η z (u+1)*p η z (v+1)) i r =
      η^(i+1)*p η z (r+1) := by
  have t := lower η z (r+1) (i+1)
  unfold minor at t
  rw [show r+1+(i+1) = i+1+r+1 by omega,
      show i+1+r+1+1 = i+2+r+1 by omega] at t
  unfold diff
  dsimp only
  linarith

variable {ι : Type} [Fintype ι]
def mixture (η : ℝ) (w z : ι → ℝ) (i j : ℕ) :=
  ∑ a, w a * (p η (z a) (i+1) * p η (z a) (j+1))

theorem from_data (w z : ι → ℝ) (mass : 0 < ∑ a, w a)
    (lo : 0 ≤ η) (hi : η < 1)
    (obs : ∀ i r, i+r < n → M i (i+r) = mixture η w z i (i+r) + T r) :
    Split n M (mixture η w z) T η := by
  refine ⟨lo,hi,by simpa [mixture,p] using mass,obs,?_⟩
  intro i r _
  unfold diff mixture
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub_left_distrib]
  have e := single η (z a) i r
  unfold diff at e
  dsimp only at e
  rw [e,show p η (z a) (0+1) = 1 from rfl]
  ring

theorem Split.d (h : Split n M G T η) {i r : ℕ} (b : i+2+r < n) :
    diff M i r = η^(i+1)*G 0 r + T r - T (r+2) := by
  rw [← h.step i r b]
  unfold diff
  rw [h.obs (i+1) r (by omega), show i+2+r = i+(r+2) by omega, h.obs i (r+2) (by omega)]
  ring

theorem Split.j (h : Split n M G T η) {i r : ℕ} (b : i+3+r < n) :
    jump M i r = η^(i+1)*(1-η)*G 0 r := by
  unfold jump
  rw [h.d (by omega),h.d (by omega),pow_succ η (i+1)]
  ring

theorem Split.zero (h : Split n M G T η) (hn : 4 ≤ n) :
    jump M 0 0 = 0 ↔ η = 0 := by
  rw [h.j (by omega),pow_one]
  simp [(sub_pos.mpr h.hi).ne',h.mass.ne']

theorem Split.ratio (h : Split n M G T η) (hn : 5 ≤ n) :
    jump M 1 0 = η * jump M 0 0 := by
  rw [h.j (by omega),h.j (by omega)]
  ring

/-- The same formula covers zero, with real division by zero defined as zero. -/
theorem Split.identify (h : Split n M G T η) (hn : 5 ≤ n) :
    jump M 1 0 / jump M 0 0 = η := by
  rw [h.ratio hn]
  by_cases e : jump M 0 0 = 0
  · rw [(h.zero (by omega)).mp e]
    simp
  exact mul_div_cancel_right₀ _ e

theorem Split.direct (h : Split n M G T η) (hp : 0 < η) {r : ℕ} (b : r+3 < n) :
    T r = M 0 r - jump M 0 r/(η*(1-η)) := by
  have u := h.obs 0 r (by omega)
  rw [zero_add] at u
  rw [u,h.j (by omega),pow_one,mul_div_cancel_left₀ _ (mul_pos hp (sub_pos.mpr h.hi)).ne']
  ring

theorem Split.advance (h : Split n M G T η) {r : ℕ} (b : r+2 < n) :
    T (r+2) = η*M 0 r + (1-η)*T r - diff M 0 r := by
  have u := h.obs 0 r (by omega)
  rw [zero_add] at u
  rw [u,h.d (by omega)]
  ring

theorem unique (h : Split n M G T η) (g : Split n M F S β) (hn : 5 ≤ n) (hp : 0 < η) :
    η = β ∧ (∀ r, r < n → T r = S r) ∧
      ∀ i r, i+r < n → G i (i+r) = F i (i+r) := by
  have eq := (h.identify hn).symm.trans (g.identify hn)
  subst β
  have t : ∀ r, r < n → T r = S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro b
      by_cases a : r+3 < n
      · rw [h.direct hp a,g.direct hp a]
      obtain ⟨j,rfl⟩ : ∃ j, r = j+2 := ⟨r-2,by omega⟩
      rw [h.advance b,g.advance b,ih j (by omega) (by omega)]
  refine ⟨rfl,t,?_⟩
  intro i r b
  linarith [h.obs i r b,g.obs i r b,t r (by omega)]

#print axioms from_data
#print axioms Split.identify
#print axioms Split.direct
#print axioms unique
end
end Passive.MomentSplit
