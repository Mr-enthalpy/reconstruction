import Std
/-! A window theorem over any Dedekind-complete ordered field, without an
analysis library. All variables are explicit. No choice of a measurable decoder. -/
namespace Passive.Core
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Close (a b δ : R) := a-b ≤ δ ∧ b-a ≤ δ

def Complete (R : Type) [LE R] :=
  ∀ A : R → Prop, (∃ a, A a) → (∃ u, ∀ a, A a → a ≤ u) →
    ∃ m, (∀ a, A a → a ≤ m) ∧ ∀ u, (∀ a, A a → a ≤ u) → m ≤ u

variable {Y Z : Type}

def Can (obs : Y → R → Prop) (r : R) :=
  ∃ D : Y → R, ∀ y t, obs y t → Close (D y) t r

theorem necessary {obs : Y → R → Prop} {r : R} (h : Can obs r)
    (y : Y) (t s : R) (a : obs y t) (b : obs y s) : Close t s (2*r) := by
  obtain ⟨D,good⟩ := h
  obtain ⟨_,_⟩ := good y t a
  obtain ⟨_,_⟩ := good y s b
  unfold Close
  grind

theorem sufficient (hc : Complete R) {obs : Y → R → Prop} {r : R}
    (h : ∀ y t s, obs y t → obs y s → Close t s (2*r)) : Can obs r := by
  have existsD (y : Y) : ∃ q, ∀ t, obs y t → Close q t r := by
    by_cases havePoint : ∃ t, obs y t
    · obtain ⟨a,ha⟩ := havePoint
      have bound (t) (ht : obs y t) : ∀ s, obs y s → s ≤ t + 2*r := by
        intro s hs
        have := (h y s t hs ht).1
        grind
      obtain ⟨m, upper, least⟩ := hc (obs y) ⟨a,ha⟩ ⟨_,bound a ha⟩
      refine ⟨m-r, ?_⟩
      intro t ht
      have := upper t ht
      have := least _ (bound t ht)
      unfold Close
      grind
    · exact ⟨0, fun t ht => False.elim (havePoint ⟨t,ht⟩)⟩
  exact ⟨fun y => Classical.choose (existsD y), fun y => Classical.choose_spec (existsD y)⟩

def Read (L : Y → Z) (obs : Y → R → Prop) (z : Z) (t : R) :=
  ∃ y, obs y t ∧ L y = z

theorem compressed_iff (hc : Complete R) (L : Y → Z) (obs : Y → R → Prop) (r : R) :
    Can (Read L obs) r ↔
    ∀ y y' t s, obs y t → obs y' s → L y = L y' → Close t s (2*r) := by
  constructor
  · intro h y y' t s p q e
    exact necessary h (L y') _ _ ⟨y,p,e⟩ ⟨y',q,rfl⟩
  · intro h
    apply sufficient hc
    rintro z t s ⟨y,p,hp⟩ ⟨y',q,hq⟩
    exact h y y' t s p q (hp.trans hq.symm)

def energy (x : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => energy x n + x n*x n

theorem energy_mono (x : Nat → R) (i n : Nat) (hi : i ≤ n) :
    energy x i ≤ energy x n := by
  induction hi with
  | refl => grind
  | @step m _ ih =>
    simp only [energy]
    have := OrderedRing.sq_nonneg (a := x m)
    grind

theorem coord {d i : Nat} {x : Nat → R} {e : R}
    (hi : i < d) (he : 0 ≤ e) (h : energy x d ≤ e*e) :
    Close (x i) 0 e := by
  have a := energy_mono x (i+1) d hi
  have b := energy_mono x 0 i (Nat.zero_le _)
  simp only [energy] at a b
  have sq : x i*x i ≤ e*e := by grind
  constructor
  · apply Classical.byContradiction; intro hv
    have hpos : 0 < x i := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show e < x i by grind) hpos
    have := OrderedRing.mul_le_mul_of_nonneg_right (show e ≤ x i by grind) he
    grind
  · apply Classical.byContradiction; intro hv
    have hpos : 0 < -x i := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show e < -x i by grind) hpos
    have := OrderedRing.mul_le_mul_of_nonneg_right (show e ≤ -x i by grind) he
    grind

def frame (u : R) (x : Nat → R) : Nat → R
  | 0 => u*x 0
  | i+1 => x i + u*x (i+1)

structure Scene (d : Nat) (x : Nat → R) : Prop where
  dark : ∀ i ≥ d, x i = 0
  nonneg : ∀ i, 0 ≤ x i
  anchor : 1 ≤ x 0
  bound : energy x d ≤ 4

def Ball (d : Nat) (e : R) (y z : Nat → R) :=
  energy (fun i => y i - z i) (d+1) ≤ e*e

def Window (d : Nat) (B E : R → Prop) (e : R) (y : Nat → R) (t : R) :=
  E t ∧ ∃ b, B b ∧ ∃ x, Scene d x ∧ Ball d e y (frame (b*t) x) ∧
    ∀ i > d, y i = 0

def ModBound (B E : R → Prop) (δ r : R) :=
  ∀ b c t s, B b → B c → E t → E s → Close (b*t) (c*s) δ → Close t s r

variable {d : Nat} {x x' y : Nat → R} {u v e r : R} {B E : R → Prop}

theorem Scene.box (h : Scene d x) (i : Nat) : 0 ≤ x i ∧ x i ≤ 2 := by
  refine ⟨h.nonneg i, ?_⟩
  by_cases hi : i < d
  · have := (coord (x := x) hi (show (0:R) ≤ 2 by grind)
        (by have := h.bound; grind)).1
    grind
  · rw [h.dark i (by omega)]
    grind

theorem step_bound {a b g h : R} (hg : 0 ≤ g) (h₁ : Close a 0 g)
    (hb : 0 ≤ b) (hb' : b ≤ h) : Close (a*b) 0 (g*h) := by
  obtain ⟨l,m⟩ := h₁
  have := OrderedRing.mul_le_mul_of_nonneg_right l hb
  have := OrderedRing.mul_le_mul_of_nonneg_right m hb
  have := OrderedRing.mul_le_mul_of_nonneg_left hb' hg
  unfold Close
  grind

theorem stable (hx : Scene d x) (hx' : Scene d x') (hv : 0 ≤ v) (hv' : 4*v ≤ 1)
    (he : 0 ≤ e) (p : Ball d e y (frame u x)) (q : Ball d e y (frame v x')) :
    Close u v (8*e) := by
  have near (i : Nat) (hi : i ≤ d) : Close (frame u x i) (frame v x' i) (2*e) := by
    have h₁ := coord (x := fun j => y j - frame u x j) (Nat.lt_succ_of_le hi) he p
    have h₂ := coord (x := fun j => y j - frame v x' j) (Nat.lt_succ_of_le hi) he q
    unfold Close at *
    grind
  have aux (g : R) (hg : 0 ≤ g) (gap : Close (u-v) 0 g) :
      Close (12*(u-v)*x 0) 0 (24*e + 8*(g+e)) := by
    have back (n i : Nat) (eq : i+n=d) :
        Close (3*(x i-x' i)) 0 (8*(g+e)) := by
      induction n generalizing i with
      | zero =>
        rw [hx.dark i (by omega), hx'.dark i (by omega)]
        unfold Close
        grind
      | succ n ih =>
        have h₀ := near (i+1) (by omega)
        simp only [frame] at h₀
        have h₁ := step_bound hg gap (hx.box (i+1)).1 (hx.box (i+1)).2
        have h₂ := step_bound (show 0 ≤ 8*(g+e) by grind)
          (ih (i+1) (by omega)) (show 0 ≤ 4*v by grind) hv'
        unfold Close at *
        grind
    have h₀ := near 0 (Nat.zero_le _)
    simp only [frame] at h₀
    have h₁ := step_bound (show 0 ≤ 8*(g+e) by grind)
      (back d 0 (by omega)) (show 0 ≤ 4*v by grind) hv'
    unfold Close at *
    grind
  have ref := hx.anchor
  cases LinearOrder.trichotomy u v with
  | inl lt =>
    have := aux (v-u) (by grind) (by unfold Close; grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left ref (show 0 ≤ v-u by grind)
    unfold Close at *
    grind
  | inr h =>
    cases h with
    | inl eq => unfold Close; grind
    | inr gt =>
      have := aux (u-v) (by grind) (by unfold Close; grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left ref (show 0 ≤ u-v by grind)
      unfold Close at *
      grind

def spot (R : Type) [Field R] (i : Nat) : R := if i = 0 then 1 else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem spot_energy (a : R) (d : Nat) :
    energy (fun i => if i = 0 then a else 0) (d+1) = a*a := by
  induction d with
  | zero => simp only [energy, if_true]; grind
  | succ d ih =>
    change energy _ (d+1) + _ = _
    rw [ih]
    simp only [Nat.succ_ne_zero, if_false]
    grind

theorem admissible (hd : 0 < d) : Scene d (spot R) := by
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, ?_⟩
  · simp [spot, show i ≠ 0 by omega]
  · unfold spot; split <;> grind
  · simp only [spot, if_true]; grind
  · cases d with
    | zero => omega
    | succ n =>
      unfold spot
      rw [spot_energy]
      grind

theorem embed (hd : 0 < d) (he : 0 ≤ e) {b m t : R}
    (hb : B b) (ht : E t) (hm : Close m (b*t) e) :
    Window d B E e (frame m (spot R)) t := by
  refine ⟨ht,b,hb,spot R,admissible hd,?_,?_⟩
  · have eq : (fun i => frame m (spot R) i - frame (b*t) (spot R) i) =
        (fun i => if i = 0 then m-b*t else 0) := by
      funext i
      cases i <;> simp only [frame,spot, Nat.succ_ne_zero, if_false, if_true] <;> grind
    unfold Ball
    rw [eq,spot_energy]
    obtain ⟨l,r⟩ := hm
    have := OrderedRing.mul_le_mul_of_nonneg_left l (show 0 ≤ e+(m-b*t) by grind)
    grind
  · intro i hi
    cases i with
    | zero => omega
    | succ j =>
      simp only [frame,spot,Nat.succ_ne_zero,show j ≠ 0 by omega, if_false]
      grind

theorem lower (hd : 0 < d) (he : 0 ≤ e) (h : Can (Window d B E e) r) :
    ModBound B E (2*e) (2*r) := by
  intro b c t s hb hc ht hs gap
  let m := (b*t+c*s)/2
  have eq : 2*m = b*t+c*s := by unfold m; grind
  unfold Close at gap
  exact necessary h (frame m (spot R)) t s
    (embed hd he hb ht (by unfold Close; grind))
    (embed hd he hc hs (by unfold Close; grind))

theorem upper (hc : Complete R) (he : 0 ≤ e)
    (range : ∀ b t, B b → E t → 0 ≤ b*t ∧ 4*(b*t) ≤ 1)
    (h : ModBound B E (8*e) (2*r)) : Can (Window d B E e) r := by
  apply sufficient hc
  rintro y t s ⟨ht,b,hb,x,hx,p,_⟩ ⟨hs,c,hc',x',hx',q,_⟩
  obtain ⟨l,m⟩ := range c s hc' hs
  exact h b c t s hb hc' ht hs (stable hx hx' l m he p q)

theorem noiseless (hc : Complete R) (hd : 0 < d)
    (range : ∀ b t, B b → E t → 0 ≤ b*t ∧ 4*(b*t) ≤ 1) :
    Can (Window d B E 0) r ↔ ModBound B E 0 (2*r) := by
  constructor
  · intro h
    have := lower hd (show (0:R) ≤ 0 by grind) h
    rwa [show (2:R)*0 = 0 by grind] at this
  · intro h
    apply upper hc (by grind) range
    rwa [show (8:R)*0 = 0 by grind]

#print axioms compressed_iff
#print axioms stable
#print axioms lower
#print axioms upper
#print axioms noiseless
end Passive.Core
