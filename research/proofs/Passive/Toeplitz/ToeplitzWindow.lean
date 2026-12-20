import Passive.Toeplitz.ToeplitzOuter
import Passive.RayWindow

namespace Passive.Toeplitz
noncomputable section
open Real Arc Ray Period Leak
open scoped ComplexConjugate

structure Budget where
  α : ℝ
  B : ℝ
  L : ℝ
  A : ℝ
  M : ℝ
  m : ℕ
  n : ℕ
  pos : 0 < α
  an : 0 ≤ A
  mn : 0 ≤ M
  dyadic : 64*L^2 ≤ (2:ℝ)^m
  order : 24*(B*(m+1))^2+1 ≤ (n:ℝ)

namespace Budget
variable (b : Budget)

def D := 4*loss b.α b.B b.m
def C := 1+b.M*b.D
def N := b.n*2^b.m
def length (k : ℕ) :=
  π+(b.N+1:ℝ)+4*π*cost b.N b.A b.M (loss b.α b.B b.m)+
    4*((k:ℝ)+1)*exp 1*b.C*(b.A*π*b.D)

def fits (a : ℂ → ℂ) :=
  Symbol a b.α b.B b.L ∧ Slope a b.A ∧ ∀ z, ‖z‖ = 1 → ‖a z‖ ≤ b.M

theorem dp : 0 < b.D := mul_pos (by norm_num) (loss_pos b.pos _ _)

theorem cp : 0 < b.C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg b.mn b.dp.le)

variable {d k : ℕ} {f g a : ℂ → ℂ} {I : Type} {r t R : ℝ} {U W : Set ℂ}
  {z : I → ℂ} {v : I → V (d+1)}

theorem sufficient (l : b.length k ≤ d) :
    π ≤ (d:ℝ) ∧ b.N < d ∧ 4*π*cost b.N b.A b.M (loss b.α b.B b.m) ≤ d ∧
    2*((k:ℝ)+1)*exp 1*b.C*(b.A*π*b.D/d) ≤ 1/2 := by
  have h := b.dp
  have m := b.cp
  have a := b.an
  have g := b.mn
  have q := loss_pos b.pos b.B b.m
  have u : 0 ≤ 4*π*cost b.N b.A b.M (loss b.α b.B b.m) := by unfold cost;positivity
  have w : 0 ≤ 4*((k:ℝ)+1)*exp 1*b.C*(b.A*π*b.D) := by positivity
  unfold length at l
  have p : π ≤ (d:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b.N]
  refine ⟨p,?_,?_,?_⟩
  · exact_mod_cast (show (b.N:ℝ) < d by linarith [pi_pos])
  · linarith [pi_pos,Nat.cast_nonneg (α := ℝ) b.N]
  rw [← mul_div_assoc,div_le_iff₀ (pi_pos.trans_le p)]
  linarith [pi_pos,Nat.cast_nonneg (α := ℝ) b.N]

theorem solve (l : b.length k ≤ d) (p : Regular a) (fit : b.fits a) :
    Inverse (op p d d) b.D := by
  obtain ⟨h,r,e,_⟩ := b.sufficient l
  exact fit.1.inverse p fit.2.1 fit.2.2 b.an b.pos b.dyadic b.order r h e

set_option maxHeartbeats 600000 in
theorem window (p : Regular f) (q : Regular g) (mg : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ b.M)
    (hn : 0 < k) (l : b.length k ≤ d) (rp : 0 < r) (rq : r < 1)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (nodes : ∀ i, z i ∈ U)
    (inside : ∀ w ∈ closure U, b.fits (down (mix f g w)))
    (outside : ∀ x ∈ frontier U, ∃ h : ℂ, h ≠ 0 ∧
      (∀ i, ‖h‖*((k:ℝ)+1)^3 < ‖x-z i‖) ∧
      ∀ j ∈ Finset.Icc 1 (k+1), sample x h j ∉ U ∧ b.fits (mix f g (sample x h j)))
    (nv : ∀ i, (pencil p q d).Left (z i) (row _ (v i)))
    (hw : IsOpen W) (hu : closure U ⊆ W)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ W) (image : ∀ x ∈ W, ‖ψ x‖ < 1)
    (surj : ∀ x ∈ Set.Icc 0 r, ∃ i, ψ (z i) = x)
    (Rpos : 0 < R) (radius : ∀ i, ∀ x ∈ W, ‖x-z i‖ ≤ R)
    (t0 : 0 < t) (t1 : t < 1) (lim : k*(t-r) ≤ r*(1-t^2))
    {φ : ℂ → ℂ} (di : DifferentiableOn ℂ φ disk) (target : Set.MapsTo φ disk (closure U))
    {u : I → ℝ} (seg : ∀ i, u i ∈ Set.Icc 0 t) (onto : ∀ x ∈ Set.Ioo 0 t, ∃ i, u i = x)
    (axis : ∀ i, φ (u i) = z i) :
    let V := closedValue (Ellipse.rapidity r)
    exp (-(k:ℝ)*V) ≤ R*(1+4*((k:ℝ)+1)*exp 1*b.C)*((k:ℝ)+1)*b.C*width k v ∧
    width k v ≤ b.C*exp 2*((k:ℝ)+1)^2 * exp (-(k:ℝ)*V) := by
  obtain ⟨pd,_,_,small⟩ := b.sufficient l
  have ep : 0 ≤ b.A*π*b.D/d := by have := b.dp;have := b.an;positivity
  refine Ray.window (P := pencil p q d) (v := v) (a := z) (φ := φ) (u := u) (ψ := ψ) hn rp rq b.cp ep small ho hb nodes ?_ ?_ (source_norm d).le nv hw hu
    hd image surj Rpos radius t0 t1 lim di target seg onto axis
  · intro w e
    have y := inside w e
    apply inner_solve p q w mg _ (b.solve l (shifted (mixed p q w)) y) b.dp.le
    intro z hz
    simpa only [down,norm_mul,Complex.norm_conj,hz,one_mul] using y.2.2 z hz
  · intro x hx
    obtain ⟨h,s,r,j⟩ := outside x hx
    refine ⟨h,s,r,fun i hi => ?_⟩
    obtain ⟨e,m⟩ := j i hi
    exact ⟨e,outer_solve p q (sample x h i) mg m.2.1 b.an pd (b.solve l (mixed p q (sample x h i)) m)⟩

#print axioms window
end Budget
end
end Passive.Toeplitz
