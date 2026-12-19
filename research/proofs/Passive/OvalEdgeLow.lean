import Passive.OvalOutside

namespace Passive.Ellipse.Segment
noncomputable section
open Polynomial Finset Sensor Principal Real Arc Exterior
variable {n k : ℕ} {e : ℝ} (I : Segment e)

def left := I.a/(1+e)
def right := I.b/(1+e)
include I in
theorem denom : 0 < 1+e := by linarith [I.low.lo]
theorem left_nn : 0 ≤ I.left := div_nonneg I.low.left I.denom.le
theorem sep_edge : I.left < I.right := div_lt_div_of_pos_right I.ab I.denom
theorem right_le : I.right ≤ 1 := by
  rw [right,div_le_iff₀ I.denom]
  linarith [I.high.right,I.low.lo]

theorem edge_low (hk : k < n) :
    exp (-(n*Exterior.rate I.left I.right 1)) / (4*(n:ℝ)^3) ≤
      √((family n I.ab e).eigen hk)/2 := by
  obtain ⟨C⟩ := chart_exists n I.low.lo
  let M := family n I.ab e
  let h := symmetric M.cont
  let v := axes h ⟨k,hk⟩
  let L := M.eigen hk
  let x := C.change.symm v
  have hn : 0 < n := by omega
  have p : 0 < L := Arc.positive I.ab _ hk
  have un : ‖v‖ = 1 := (axes h).orthonormal.1 _
  have ev : gram M.cont v = L • v := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis (dim n) ⟨k,hk⟩
  have g : inner ℝ v (gram M.cont v) = L := by
    rw [ev,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  have bd (z : ℝ) (hz : z ∈ Set.Icc (-I.right) (-I.left)) :
      |(poly n x).eval z| ≤ (n:ℝ)*√L := by
    have a := (div_le_iff₀ I.denom).mp (show I.a/(1+e) ≤ -z by
      simpa [left] using neg_le_neg hz.2)
    have b := (le_div_iff₀ I.denom).mp (show -z ≤ I.b/(1+e) by
      simpa [right] using neg_le_neg hz.1)
    let t : I.X := ⟨-((1+e)*z),by constructor <;> linarith⟩
    have q := M.eval hn v t
    rw [g] at q
    rw [C.identity,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt p.le]
    apply q.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-1)]) p.le
  have hp : (poly n x).natDegree < n := Exterior.degree _ hn
  have y := C.est x (M := (n:ℝ)*(2*(n*√L)*exp (n*Exterior.rate I.left I.right 1))) (by
    intro i
    have c := Exterior.coefficients I.left_nn I.sep_edge hp bd i.val
    have r : (poly n x).coeff i.val = x i := congrFun (readback (coords n x)) i
    rwa [r] at c)
  rw [show C.change x = v from C.change.apply_symm_apply _,un] at y
  rw [exp_neg,div_le_iff₀ (by positivity),inv_le_iff_one_le_mul₀ (exp_pos _)]
  change 1 ≤ √L / 2 * _ * _
  linarith

#print axioms edge_low
end
end Passive.Ellipse.Segment
