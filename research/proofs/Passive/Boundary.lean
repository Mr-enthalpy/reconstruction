import Std

/-! The finite transfer identity in (42). The shifted indexing stores P_{j-1}
at j, so the zero boundary is a genuine coordinate, not a truncated subtraction. -/
namespace Passive.Boundary
variable {K : Type} [Lean.Grind.Field K]

def p (η z : K) : Nat → K
  | 0 => 0
  | 1 => 1
  | n+2 => z * p η z (n+1) - η * p η z n

def minor (η z : K) (i j : Nat) :=
  p η z i * p η z (j+1) - p η z (i+1) * p η z j

theorem reduce (η z : K) (i j : Nat) :
    minor η z (i+1) (j+1) = η * minor η z i j := by
  unfold minor
  simp only [p]
  grind

theorem lower (η z : K) (i j : Nat) :
    minor η z (i+j) j = η^j * p η z i := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, minor, p]
    grind
  | succ j ih =>
    rw [← Nat.add_assoc, reduce, ih]
    grind

theorem upper (η z : K) (i j : Nat) :
    minor η z i (j+i) = -(η^i * p η z j) := by
  rw [← lower η z j i]
  unfold minor
  grind

def mix (η z b c : K) (j : Nat) :=
  (1+η*b)*p η z (j+1) - η*c*p η z j

theorem interior (η z b c : K) (j : Nat) :
    mix η z b c (j+2) - z * mix η z b c (j+1) + η * mix η z b c j = 0 := by
  unfold mix
  simp only [p]
  grind

/-- The zeroth column after including the missing left sample.
b and c are the leakage functional applied to the shifted and original rays. -/
theorem edge (η z b c : K) :
    mix η z b c 1 - z * mix η z b c 0 +
    η*((1+η*b)*c - η*c*b) = 0 := by
  simp only [mix, p]
  grind

#print axioms lower
#print axioms upper
#print axioms interior
#print axioms edge
end Passive.Boundary
