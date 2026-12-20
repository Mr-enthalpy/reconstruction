import Passive.CayleyStationary

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim) (μ : Measure I.X) [IsProbabilityMeasure μ]

def shapeFactor := cayley I.a ^ 2 + cayley I.b ^ 2 - 2
def thirdTerm (x : I.X) := cayley x.val * ((cayley x.val)^2-1)/4

theorem third_cont : Continuous I.thirdTerm :=
  (I.C_cont.mul ((I.C_cont.pow 2).sub continuous_const)).div_const 4

theorem third_identity (q : I.b ≤ 1/3) (h : I.minimizing μ) :
    8*(∫ x, I.thirdTerm x ∂μ) = I.shapeFactor * I.peak μ := by
  let f := fun x : I.X => cayley x.val
  let g := I.thirdTerm
  have a : Continuous f := I.C_cont
  have b : Continuous g := I.third_cont
  let H := fun z : I.X × I.X => g z.1 * f z.2
  let J := fun z : I.X × I.X => f z.1 * g z.2
  let K := fun z : I.X × I.X => f z.1 * f z.2
  have i : Integrable H (μ.prod μ) :=
    ((b.comp continuous_fst).mul (a.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have j : Integrable J (μ.prod μ) :=
    ((a.comp continuous_fst).mul (b.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have k : Integrable K (μ.prod μ) :=
    ((a.comp continuous_fst).mul (a.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have eq : I.direction = fun z => 4*(H z + J z) - I.shapeFactor*K z := by
    funext z
    unfold H J K f g direction Warp.oddPart thirdTerm shapeFactor
    ring
  have m := I.deform_stationary q μ h
  have ij : Integrable (fun z => H z + J z) (μ.prod μ) := i.add j
  rw [eq,integral_sub (ij.const_mul _) (k.const_mul _),integral_const_mul,
    integral_const_mul,integral_add i j] at m
  unfold H J K at m
  rw [integral_prod_mul g f,integral_prod_mul f g,integral_prod_mul f f] at m
  have p : 0 < I.peak μ := zero_lt_one.trans_le (I.peak_range μ).1
  apply mul_left_cancel₀ p.ne'
  change (∫ x, f x ∂μ)*(8*∫ x, g x ∂μ) = (∫ x, f x ∂μ)*(I.shapeFactor*∫ x, f x ∂μ)
  linarith only [m]

theorem third_moment (q : I.b ≤ 1/3) (h : I.minimizing μ) :
    2*(∫ x, (cayley x.val)^3 ∂μ) = (cayley I.a ^ 2 + cayley I.b ^ 2) * I.peak μ := by
  have j := I.third_identity μ q h
  have a : Integrable (fun x : I.X => cayley x.val) μ :=
    I.C_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Integrable (fun x : I.X => cayley x.val ^ 3) μ :=
    (I.C_cont.pow 3).integrable_of_hasCompactSupport (.of_compactSpace _)
  have eq : I.thirdTerm = fun x => ((cayley x.val)^3-cayley x.val)/4 := by
    funext x
    unfold thirdTerm
    ring
  rw [eq,integral_div,integral_sub b a,shapeFactor,← peak] at j
  linarith

#print axioms third_identity
#print axioms third_moment
end
end Passive.Ellipse.Rim
