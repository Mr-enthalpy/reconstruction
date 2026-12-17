import Passive.Core

namespace Passive.Core
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Band (l h t : R) := l ≤ t ∧ t ≤ h

/-- An ordered pair contributes only if the expanded effective intervals touch. -/
def PairTest (B : R → Prop) (l h δ r : R) :=
  ∀ b c, B b → B c → b ≤ c → c*l-b*h ≤ δ →
    h-l ≤ r ∨ (c-b)*h+δ ≤ c*r

variable {B : R → Prop} {l h δ r : R}

theorem test_nec (pos : ∀ b, B b → 0 < b) (lo : 0 ≤ l) (lh : l ≤ h)
    (hd : 0 ≤ δ) (m : ModBound B (Band l h) δ r) : PairTest B l h δ r := by
  intro b c hb hc bc hit
  have cp := pos c hc
  by_cases touch : b*h-c*l ≤ δ
  · exact Or.inl (m b c h l hb hc ⟨lh,by grind⟩ ⟨by grind,lh⟩ ⟨touch,hit⟩).1
  · right
    let s := (b*h-δ)/c
    have nz : c ≠ 0 := by grind
    have eq : c*s = b*h-δ := by unfold s; grind
    have ls : l ≤ s := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left cp).mp
      grind
    have sh : s ≤ h := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left cp).mp
      have := OrderedRing.mul_le_mul_of_nonneg_right bc (show 0 ≤ h by grind)
      grind
    have d := (m b c h s hb hc ⟨lh,by grind⟩ ⟨ls,sh⟩ (by unfold Close; grind)).1
    have := OrderedRing.mul_le_mul_of_nonneg_left d (show 0 ≤ c by grind)
    grind

theorem test_suff (pos : ∀ b, B b → 0 < b) (lo : 0 ≤ l) (hd : 0 ≤ δ)
    (m : PairTest B l h δ r) : ModBound B (Band l h) δ r := by
  have one (b c t s : R) (hb : B b) (hc : B c) (ht : Band l h t) (hs : Band l h s)
      (gap : Close (b*t) (c*s) δ) : t-s ≤ r := by
    obtain ⟨lt,th⟩ := ht
    obtain ⟨ls,sh⟩ := hs
    obtain ⟨p,q⟩ := gap
    have cp := pos c hc
    have bp := pos b hb
    have cn : 0 ≤ c := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left cp).mp
    by_cases bc : b ≤ c
    · have := OrderedRing.mul_le_mul_of_nonneg_left th (show 0 ≤ b by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left ls cn
      have hit : c*l-b*h ≤ δ := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left th (show 0 ≤ c-b by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left (show t-s ≤ h-l by grind) cn
      cases m b c hb hc bc hit with
      | inl d =>
        have := OrderedRing.mul_le_mul_of_nonneg_left d cn
        grind
      | inr d => grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left (show l ≤ h by grind) cn
      have := OrderedRing.mul_le_mul_of_nonneg_right (show c ≤ b by grind) (show 0 ≤ t by grind)
      cases m c c hc hc (by grind) (by grind) with
      | inl d =>
        have := OrderedRing.mul_le_mul_of_nonneg_left (show t-s ≤ r by grind) cn
        grind
      | inr d => grind
  intro b c t s hb hc ht hs gap
  exact ⟨one b c t s hb hc ht hs gap,one c b s t hc hb hs ht ⟨gap.2,gap.1⟩⟩

theorem test_iff (pos : ∀ b, B b → 0 < b) (lo : 0 ≤ l) (lh : l ≤ h)
    (hd : 0 ≤ δ) : ModBound B (Band l h) δ r ↔ PairTest B l h δ r :=
  ⟨test_nec pos lo lh hd, test_suff pos lo hd⟩

theorem exact_window (complete : Complete R) {d : Nat} (hd : 0 < d)
    (pos : ∀ b, B b → 0 < b) (lo : 0 ≤ l) (lh : l ≤ h)
    (small : ∀ b, B b → 4*(b*h) ≤ 1) :
    Can (Window d B (Band l h) 0) r ↔ PairTest B l h 0 (2*r) := by
  refine (noiseless complete hd ?_).trans (test_iff pos lo lh (by grind))
  intro b t hb ht
  have bn : 0 ≤ b := by have := pos b hb; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left ht.2 bn
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ t by have := ht.1; grind) bn
  have := small b hb
  grind

#print axioms test_iff
#print axioms exact_window
def separated (b : R) := b = 1 ∨ b = 3
def touching (b : R) := b = 1 ∨ b = 2 ∨ b = 3

/-- With the same two extreme gains, the isolated branches are stable. -/
theorem isolated (complete : Complete R) {a e : R} (ha : 0 < a) (hh : 24*a ≤ 1)
    (he : 0 ≤ e) (gap : 8*e < a) (d : Nat) :
    Can (Window d separated (Band a (2*a)) e) (4*e) := by
  apply upper complete he
  · intro b t hb ht
    unfold separated at hb
    unfold Band at ht
    rcases hb with rfl | rfl <;> grind
  · apply test_suff (by intro b hb; unfold separated at hb; grind) (by grind) (by grind)
    intro b c hb hc bc hit
    unfold separated at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> grind

theorem touching_limit (complete : Complete R) {a e : R} (ha : 0 < a)
    (he : 0 ≤ e) {d : Nat} (hd : 0 < d) :
    Can (Window d touching (Band a (2*a)) e) r ↔ a ≤ 2*r := by
  constructor
  · intro h
    have m := lower hd he h
    have := (m 1 2 (2*a) a (by unfold touching; grind) (by unfold touching; grind)
      (by unfold Band; grind) (by unfold Band; grind) (by unfold Close; grind)).1
    grind
  · intro h
    apply sufficient complete
    intro y t s p q
    have := p.1
    have := q.1
    unfold Close
    grind [Band]

theorem gap_closed (complete : Complete R) {a e : R} (ha : 0 < a)
    (hit : a ≤ 2*e) {d : Nat} (hd : 0 < d) :
    Can (Window d separated (Band a (2*a)) e) r ↔ a ≤ 2*r := by
  constructor
  · intro h
    have m := lower hd (show 0 ≤ e by grind) h
    have := (m 1 3 (2*a) a (by unfold separated; grind) (by unfold separated; grind)
      (by unfold Band; grind) (by unfold Band; grind) (by unfold Close; grind)).1
    grind
  · intro h
    apply sufficient complete
    intro y t s p q
    have := p.1
    have := q.1
    unfold Close
    grind [Band]

#print axioms isolated
#print axioms touching_limit
#print axioms gap_closed
end Passive.Core
