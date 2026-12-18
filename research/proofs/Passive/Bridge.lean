import Passive.Signals

/-! Turning a collision of noisy frames into an exact one on the same readout. -/
namespace Passive.Repair
open Core Satellite
noncomputable section

def liftScene (k : ℝ) (h : Vec) (i : ℕ) := spot ℝ i + k*plus (h i)

variable {d : ℕ} {k u v η δ ε l t s : ℝ} {h x x' y y' w : Vec}

theorem positive_energy (h : Vec) (n : ℕ) :
    energy (fun i => plus (h i)) n ≤ energy h n := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have a := parts (h n)
    simp only [energy]
    nlinarith [a.1,a.2.1, sq_abs (h n)]

theorem neg_energy (h : Vec) (n : ℕ) :
    energy (fun i => -h i) n = energy h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [energy,ih,neg_mul_neg]

theorem lift_ok (hd : 0 < d) (hk : 0 ≤ k) (top : k ≤ 1/64)
    (dark : Dark d h) (hb : energy h d ≤ 4096) : Scene d (liftScene k h) := by
  have base := admissible (R := ℝ) hd
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    simp [liftScene,dark i hi,plus,spot,show i ≠ 0 by omega]
  · intro i
    exact add_nonneg (base.nonneg i) (mul_nonneg hk (parts _).1)
  · exact le_add_of_le_of_nonneg base.anchor (mul_nonneg hk (parts _).1)
  · have a := energy_transfer (fun i => plus (h i)) (spot ℝ) (liftScene k h) k d
      (fun _ => rfl)
    have b : energy (spot ℝ) d = 1 := by
      cases d with
      | zero => omega
      | succ n => simpa [spot] using spot_energy (1:ℝ) n
    have c := mul_le_mul_of_nonneg_left ((positive_energy h d).trans hb) (mul_self_nonneg k)
    have g : k*k ≤ 1/4096 := by nlinarith
    linarith

theorem lift_diff (h : Vec) (k : ℝ) (i : ℕ) :
    liftScene k h i - liftScene k (fun j => -h j) i = k*h i := by
  unfold liftScene
  linarith [congrArg (fun a : ℝ => k*a) (parts (h i)).2.2]

theorem exact_out (tail : Tail v η δ w h)
    (head : δ = k*(w 0 - step v δ (h 0) - η*h 1)) (i : ℕ) :
    out (v+δ) η (liftScene k h) i - out v η (liftScene k (fun j => -h j)) i =
      k*w i := by
  have p := lift_diff h k i
  have q := lift_diff h k (i+1)
  have mp := congrArg (fun a : ℝ => v*a) p
  have mq := congrArg (fun a : ℝ => η*a) q
  dsimp only at mp mq
  have a : liftScene k h i = spot ℝ i + k*plus (h i) := rfl
  have ma := congrArg (fun z : ℝ => δ*z) a
  dsimp only at ma
  cases i with
  | zero =>
    simp only [out,right]
    simp only [spot,if_true] at ma
    unfold step at head
    linarith
  | succ i =>
    simp only [out,right]
    simp only [spot,Nat.succ_ne_zero,if_false] at ma
    have r := congrArg (fun z : ℝ => k*z) (tail i)
    dsimp only [step] at r
    linarith [lift_diff h k i]

/-- A readout need only preserve zero differences under scaling. -/
def Homogeneous {Z : Type} (L : Vec → Z) :=
  ∀ f g p q : Vec, ∀ k : ℝ, L f = L g →
    (∀ i, p i - q i = k*(f i - g i)) → L p = L q

theorem transfer_eq {Z : Type} {L : Vec → Z} (hom : Homogeneous L)
    (hn : 0 ≤ η) (hδ : (1+l*η)*t = (1+l*η)*s + δ)
    (tail : Tail ((1+l*η)*s) η δ (deltaImage η y y') h)
    (head : δ = k*(deltaImage η y y' 0 - step ((1+l*η)*s) δ (h 0) - η*h 1))
    (hy : Dark (d+1) y) (hy' : Dark (d+1) y') (same : L y = L y') :
    L (crop d (raw η l t (liftScene k h))) =
    L (crop d (raw η l s (liftScene k (fun j => -h j)))) := by
  apply hom y y' _ _ k same
  intro i
  by_cases hi : i ≤ d
  · rw [crop, crop, if_pos hi, if_pos hi]
    apply mul_left_cancel₀ (show 1+η ≠ 0 by linarith)
    rw [mul_sub,← out_raw _ _ _ hn,← out_raw _ _ _ hn,hδ, exact_out tail head]
    unfold deltaImage gain
    ring
  · rw [crop,crop,if_neg hi,if_neg hi,hy i (by omega),hy' i (by omega)]
    ring

#print axioms lift_ok
#print axioms exact_out
#print axioms transfer_eq
end
end Passive.Repair
