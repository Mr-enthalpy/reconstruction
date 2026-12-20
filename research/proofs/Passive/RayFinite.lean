import Passive.RayEuclidean
import Passive.RayFekete
import Passive.RayUpper
import Passive.RayScale

namespace Passive.Ray
noncomputable section
open Real Period Leak
variable {r t : ℝ} {d k : ℕ}

theorem equation43 (p : 0 < r) (q : r < 1) :
    ratio r = closedValue (Ellipse.rapidity r) := by
  let D := Ellipse.rapidity r
  have e : exp (-2*D) = comp r := by
    have a : 0 < Ellipse.Rim.cayley r := div_pos (by linarith) (by linarith)
    rw [show -2*D = -log (Ellipse.Rim.cayley r) by unfold D Ellipse.rapidity;ring,
      exp_neg,exp_log a,Ellipse.Rim.cayley,inv_div,comp]
  have g : exp (-4*D) = (exp (-2*D))^2 := by rw [_root_.sq,← exp_add];congr 1; ring
  have u := dual p
  change ratio r = π*Period.K (exp (-2*D))/Period.K (√(1-exp (-4*D)))
  rw [g,e,show 1-comp r^2 = cross r^2 by linarith,sqrt_sq (cross_bounds p q).1.le,
    K_eq (show comp r^2+cross r^2 = 1 by linarith),K_eq u,ratio]

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {P : Pencil X (Space d)} {U W : Set ℂ} {a : I → ℂ} {v : I → V d}
  {C E R B H : ℝ}

/-- The finite comparison that reduces (44) to two linear solves, one
analytic continuation and control of the two interval endpoints. -/
theorem finite (hn : 0 < k) (p : 0 < r) (q : r < 1)
    (transfer : ∀ s : Fin (k+1) → I, P.Transfer (fun i => a (s i)) U C E)
    (nv : ∀ i, row d (v i) P.e = 1 ∧ ∀ x, row d (v i) (P.F x) = a i*row d (v i) (P.G x))
    (hw : IsOpen W) (hu : closure U ⊆ W)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ W) (image : ∀ z ∈ W, ‖ψ z‖ < 1)
    (surj : ∀ x ∈ Set.Icc 0 r, ∃ i, ψ (a i) = x)
    (rp : 0 < R) (radius : ∀ i, ∀ z ∈ W, ‖z-a i‖ ≤ R)
    (bp : 0 < B) (box : ∀ i, 1 ≤ len (v i) ∧ len (v i) ≤ B)
    (t0 : 0 < t) (t1 : t < 1) (lim : k*(t-r) ≤ r*(1-t^2))
    {u : I → ℝ} (inside : ∀ i, u i ∈ Set.Icc 0 t) (onto : ∀ x ∈ Set.Ioo 0 t, ∃ i, u i = x)
    (hp : 0 ≤ H) (extend : Extension v u H) :
    let A := closedValue (Ellipse.rapidity r)
    exp (-(k:ℝ)*A) ≤ R*(1+4*((k:ℝ)+1)*exp 1*C)*((k:ℝ)+1)*B*width k v ∧
    width k v ≤ H*exp 2*((k:ℝ)+1)^2 * exp (-(k:ℝ)*A) := by
  intro A
  have e : A = ratio r := (equation43 p q).symm
  rw [e]
  constructor
  · obtain ⟨y,h,m⟩ := fekete k p q
    choose s hs using fun i => surj _ (h i)
    exact (transfer s).euclidean v s (fun i => nv (s i)) hw hu hd image hs rp
      (fun i => radius (s i)) bp (fun i => (box (s i)).2) m
  · have b := extend.upper t0 t1 hp (fun i => (box i).1) inside onto k
    apply b.trans
    apply le_trans (mul_le_mul_of_nonneg_left (scale_rate p q t0 t1 hn lim) (by positivity))
    exact le_of_eq (by ring)

#print axioms equation43
#print axioms finite
end
end Passive.Ray
