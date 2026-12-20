import Passive.RayExtension

namespace Passive.Ray
noncomputable section
open Real Period Leak
variable {d k : ℕ} {I : Type} {r t C E R : ℝ}
  {P : Pencil (Space d) (Space (d+1))} {a : I → ℂ} {v : I → V (d+1)}
  {U W : Set ℂ}

theorem row_bounds {z : ℂ} {x : V (d+1)} (e : ‖P.e‖ ≤ 1)
    (nv : P.Left z (row _ x)) (solve : P.inner C z) :
    1 ≤ len x ∧ len x ≤ C := by
  have b := (row_le x P.e).trans (mul_le_of_le_one_right (pos _) e)
  rw [nv.1,norm_one] at b
  let p := (Sensor.coords (d+1)).symm x
  have eq : ‖p‖ = len x := by rw [← Sensor.norm_coords];simp [p]
  have m := nv.estimate solve (complexify p)
  rw [complex_row,Complex.norm_real,Real.norm_eq_abs,complex_norm] at m
  change |inner ℝ p p| ≤ C*‖p‖ at m
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),eq,_root_.sq] at m
  exact ⟨b,le_of_mul_le_mul_right m (by linarith)⟩

/-- All the linear solves are at the same finite window size. The outer
test is needed only for e, with no inverse required for the other columns. -/
theorem window (hn : 0 < k) (p : 0 < r) (q : r < 1) (cp : 0 < C) (ep : 0 ≤ E)
    (small : 2*((k:ℝ)+1)*exp 1*C*E ≤ 1/2)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (nodes : ∀ i, a i ∈ U)
    (solve : ∀ z ∈ closure U, P.inner C z)
    (test : ∀ x ∈ frontier U, ∃ h : ℂ, h ≠ 0 ∧
      (∀ i, ‖h‖*((k:ℝ)+1)^3 < ‖x-a i‖) ∧
      ∀ j ∈ Finset.Icc 1 (k+1), sample x h j ∉ U ∧ P.outer C E (sample x h j))
    (unit : ‖P.e‖ ≤ 1) (nv : ∀ i, P.Left (a i) (row _ (v i)))
    (hw : IsOpen W) (hu : closure U ⊆ W)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ W) (image : ∀ z ∈ W, ‖ψ z‖ < 1)
    (surj : ∀ x ∈ Set.Icc 0 r, ∃ i, ψ (a i) = x)
    (rp : 0 < R) (radius : ∀ i, ∀ z ∈ W, ‖z-a i‖ ≤ R)
    (t0 : 0 < t) (t1 : t < 1) (lim : k*(t-r) ≤ r*(1-t^2))
    {φ : ℂ → ℂ} (di : DifferentiableOn ℂ φ disk) (target : Set.MapsTo φ disk (closure U))
    {u : I → ℝ} (inside : ∀ i, u i ∈ Set.Icc 0 t) (onto : ∀ x ∈ Set.Ioo 0 t, ∃ i, u i = x)
    (axis : ∀ i, φ (u i) = a i) :
    let A := closedValue (Ellipse.rapidity r)
    exp (-(k:ℝ)*A) ≤ R*(1+4*((k:ℝ)+1)*exp 1*C)*((k:ℝ)+1)*C*width k v ∧
    width k v ≤ C*exp 2*((k:ℝ)+1)^2 * exp (-(k:ℝ)*A) := by
  have tr (s : Fin (k+1) → I) : P.Transfer (fun i => a (s i)) U C E := by
    refine ⟨ho,hb,fun i => nodes _,cp.le,ep,by simpa using small,
      fun z hz => solve z hz.1,fun x hx => ?_⟩
    obtain ⟨h,l,b,f⟩ := test x hx
    exact ⟨h,l,fun i => by simpa using b (s i),f⟩
  have dim : Module.finrank ℂ (Space (d+1)) = 1 + Module.finrank ℂ (Space d) := by
    simp [Space,add_comm]
  have ext := Pencil.extend_from_solve dim solve nv di target axis fun i => by
    rw [abs_of_nonneg (inside i).1]; exact (inside i).2.trans_lt t1
  exact finite hn p q tr nv hw hu hd image surj rp radius cp
    (fun i => row_bounds unit (nv i) (solve _ (subset_closure (nodes i))))
    t0 t1 lim inside onto cp.le ext

#print axioms window
end
end Passive.Ray
