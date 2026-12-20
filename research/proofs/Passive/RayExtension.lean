import Passive.RayAnalytic
import Passive.RayFinite

namespace Passive.Ray
noncomputable section
open Real Leak
variable {d : ℕ} {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {P : Pencil X (Space d)} {U : Set ℂ} {a : I → ℂ} {v : I → V d}
  {u : I → ℝ} {C : ℝ}

def complexify (p : Sensor.Space d) : Space d := WithLp.toLp 2 fun i => (p i:ℂ)

theorem complex_norm (p : Sensor.Space d) : ‖complexify p‖ = ‖p‖ := by
  simp [EuclideanSpace.norm_eq,complexify]

theorem complex_row (x : V d) (p : Sensor.Space d) :
    row d x (complexify p) = ↑(inner ℝ ((Sensor.coords d).symm x) p) := by
  rw [PiLp.inner_apply,Complex.ofReal_sum]
  change ∑ i, (x i:ℂ)*(p i:ℂ) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x i:ℂ)*(p i:ℂ) = ↑(inner ℝ (x i) (p i))
  rw [RCLike.inner_apply]
  simp [mul_comm]

theorem Pencil.extend_from_solve [FiniteDimensional ℂ X]
    (dim : Module.finrank ℂ (Space d) = 1 + Module.finrank ℂ X)
    (solve : ∀ z ∈ U, P.inner C z) (nv : ∀ i, P.Left (a i) (row d (v i)))
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ disk) (image : Set.MapsTo φ disk U)
    (axis : ∀ i, φ (u i) = a i) (small : ∀ i, |u i| < 1) : Extension v u C := by
  classical
  have g (z : ℂ) : ∃ f, z ∈ U → P.Left z f := by
    by_cases p : z ∈ U
    · obtain ⟨f,h⟩ := left_exists dim (solve z p)
      exact ⟨f,fun _ => h⟩
    · exact ⟨0,fun h => (p h).elim⟩
  choose f hf using g
  intro p
  refine ⟨fun w => f (φ w) (complexify p),
    (holomorphic hf solve (complexify p)).comp hd image,?_,?_⟩
  · intro z hz
    simpa only [complex_norm] using
      (hf _ (image hz)).estimate (solve _ (image hz)) (complexify p)
  · intro i
    have l : a i ∈ U := by
      rw [← axis i]
      exact image (by simpa [disk] using small i)
    dsimp only
    rw [axis,(hf _ l).unique (nv i) (solve _ l),complex_row]

#print axioms Pencil.extend_from_solve
end
end Passive.Ray
