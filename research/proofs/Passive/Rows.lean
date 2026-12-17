import Passive.Core
namespace Passive.Core
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Horner evaluation on the finite segment [j, j+n). -/
def row (z : R) (x : Nat → R) (j : Nat) : Nat → R
  | 0 => 0
  | n+1 => x j - z * row z x (j+1) n

variable {d : Nat} {u v z e : R} {x x' y y' : Nat → R}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem linear (z a : R) (x y : Nat → R) (j n : Nat) :
    row z (fun i => a*x i+y i) j n = a*row z x j n + row z y j n := by
  induction n generalizing j with
  | zero => simp only [row]; grind
  | succ n ih => simp only [row,ih]; grind

theorem cancel (u z : R) (hx : Scene d x) :
    row z (frame u x) 0 (d+1) = (u-z)*row z x 0 d := by
  have endzero (k m : Nat) (hh : k+m=d) :
      row z x k (m+1) = row z x k m := by
    induction m generalizing k with
    | zero =>
      simp only [row,hx.dark k (by omega)]
      grind
    | succ m hrec =>
      simp only [row]
      rw [show x (k+1) - z * row z x (k+1+1) m = row z x (k+1) m
        from hrec (k+1) (by omega)]
  have tail (n j : Nat) (h : j+n=d) :
      row z (frame u x) (j+1) n = row z x j n + u*row z x (j+1) n := by
    induction n generalizing j with
    | zero => simp only [row]; grind
    | succ n ih =>
      have ih' := ih (j+1) (by omega)
      have t := endzero (j+1) n (by omega)
      simp only [row,frame] at t ⊢
      grind
  have t := tail d 0 (by omega)
  have h := endzero 0 d (by omega)
  simp only [row] at h
  simp only [row,frame]
  grind

theorem rowBound (hz : 0 ≤ z) (hz' : 4*z ≤ 1) {m : R} (hm : 0 ≤ m)
    (x : Nat → R) (j n : Nat) (h : ∀ i, j ≤ i → i < j+n → Close (x i) 0 m) :
    Close (3*row z x j n) 0 (4*m) := by
  induction n generalizing j with
  | zero => simp only [row]; unfold Close; grind
  | succ n ih =>
    have tail := ih (j+1) (fun i l r => h i (by omega) (by omega))
    have prod := step_bound (show 0 ≤ 4*m by grind) tail (show 0 ≤ 4*z by grind) hz'
    have head := h j (by omega) (by omega)
    simp only [row]
    unfold Close at *
    grind

theorem positive_row (hd : 0 < d) (hz : 0 ≤ z) (hz' : 4*z ≤ 1) (hx : Scene d x) :
    1 ≤ 3*row z x 0 d ∧ 3*row z x 0 d ≤ 8 := by
  have box (i : Nat) : Close (x i) 0 2 := by
    have := hx.box i
    unfold Close
    grind
  have full := rowBound hz hz' (show (0:R) ≤ 2 by grind) x 0 d (fun i _ _ => box i)
  refine ⟨?_,by unfold Close at full; grind⟩
  cases d with
  | zero => omega
  | succ n =>
    have tail := rowBound hz hz' (show (0:R) ≤ 2 by grind) x 1 n (fun i _ _ => box i)
    have prod := step_bound (show (0:R) ≤ 4*2 by grind) tail (show 0 ≤ 4*z by grind) hz'
    have := hx.anchor
    simp only [row]
    unfold Close at prod
    grind

theorem rowNoise (hz : 0 ≤ z) (hz' : 4*z ≤ 1) (he : 0 ≤ e) (h : Ball d e y y') :
    Close (3*row z y 0 (d+1)) (3*row z y' 0 (d+1)) (4*e) := by
  have diff (j n : Nat) : row z (fun i => y i-y' i) j n = row z y j n - row z y' j n := by
    induction n generalizing j with
    | zero => simp only [row]; grind
    | succ n ih => simp only [row,ih]; grind
  have a := rowBound hz hz' he (fun i => y i-y' i) 0 (d+1)
    (fun i _ h' => coord (x := fun i => y i-y' i) (show i < d+1 by omega) he h)
  rw [diff] at a
  unfold Close at *
  grind

#print axioms linear
#print axioms cancel
#print axioms positive_row
#print axioms rowNoise
/-- A single readout separates opposite effective gains even with unknown brightness. -/
theorem row_obstruction (hd : 0 < d) (hz : 0 ≤ z) (hz' : 4*z ≤ 1)
    (he : 0 ≤ e) (p : Ball d e y (frame u x)) (q : Ball d e y' (frame v x'))
    (hx : Scene d x) (hx' : Scene d x')
    {η : R} (loss : Close (3*row z y 0 (d+1)) (3*row z y' 0 (d+1)) η) :
    (∀ a b : R, 0 ≤ a → 0 ≤ b → z-u ≤ a → v-z ≤ b →
        u-v ≤ 8*e + η + 7*(a+b)) := by
  intro a b ha hb au bv
  have raw := rowNoise hz hz' he p
  have raw' := rowNoise hz hz' he q
  rw [cancel u z hx] at raw
  rw [cancel v z hx'] at raw'
  obtain ⟨l,h⟩ := positive_row hd hz hz' hx
  obtain ⟨l',h'⟩ := positive_row hd hz hz' hx'
  have := OrderedRing.mul_le_mul_of_nonneg_right au (show 0 ≤ 3*row z x 0 d-1 by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right bv (show 0 ≤ 3*row z x' 0 d-1 by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 3*row z x 0 d-1 ≤ 7 by grind) ha
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 3*row z x' 0 d-1 ≤ 7 by grind) hb
  unfold Close at *
  grind

theorem between (hd : 0 < d) (hz : 0 ≤ z) (hz' : 4*z ≤ 1)
    (he : 0 ≤ e) (p : Ball d e y (frame u x)) (q : Ball d e y' (frame v x'))
    (hx : Scene d x) (hx' : Scene d x') (a : z ≤ u) (b : v ≤ z)
    (same : row z y 0 (d+1) = row z y' 0 (d+1)) : u-v ≤ 8*e := by
  have m := row_obstruction hd hz hz' he p q hx hx' (η := 0)
    (by unfold Close; grind) 0 0 (by grind) (by grind) (by grind) (by grind)
  grind

/-- Weights may be implicit. For every ordered pair which must be distinguished,
a single separating node may depend on that pair. Loss is on the entire
admissible collision fiber of the fixed readout L. -/
theorem projected (hc : Complete R) (hd : 0 < d) (he : 0 ≤ e)
    {Z : Type} (L : (Nat → R) → Z) {B E : R → Prop} {r : R}
    (test : ∀ b c t s, B b → B c → E t → E s → c*s ≤ b*t → ¬ Close t s (2*r) →
      ∃ z a a' η : R, 0 ≤ z ∧ 4*z ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ a' ∧
      z-b*t ≤ a ∧ c*s-z ≤ a' ∧ 8*e + η + 7*(a+a') < b*t-c*s ∧
      ∀ f g, Window d B E e f t → Window d B E e g s → L f = L g →
        Close (3*row z f 0 (d+1)) (3*row z g 0 (d+1)) η) :
    Can (Read L (Window d B E e)) r := by
  rw [compressed_iff hc]
  intro f g t s ft gs eq
  apply Classical.byContradiction
  intro bad
  have f0 := ft
  have g0 := gs
  obtain ⟨ht,b,hb,x,hx,p,_⟩ := ft
  obtain ⟨hs,c,hc',x',hx',q,_⟩ := gs
  by_cases ord : c*s ≤ b*t
  · obtain ⟨z,a,a',η,hz,hz',ha,ha',au,bv,sep,loss⟩ := test b c t s hb hc' ht hs ord bad
    have := row_obstruction hd hz hz' he p q hx hx' (loss f g f0 g0 eq) a a' ha ha' au bv
    grind
  · have bad' : ¬ Close s t (2*r) := fun h => bad ⟨h.2,h.1⟩
    obtain ⟨z,a,a',η,hz,hz',ha,ha',au,bv,sep,loss⟩ := test c b s t hc' hb hs ht (by grind) bad'
    have := row_obstruction hd hz hz' he q p hx' hx (loss g f g0 f0 eq.symm) a a' ha ha' au bv
    grind

#print axioms row_obstruction
#print axioms between
#print axioms projected
end Passive.Core
