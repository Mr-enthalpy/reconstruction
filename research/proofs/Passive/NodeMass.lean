import Passive.NodeLayer
import Passive.NodeRate

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b C : ℝ} {k m : ℕ} {g : ℝ → ℂ} {z : ℂ}

theorem weighted (h : Profile C (fun u => k*masses μ g z u)) (mg : Measurable g)
    (box : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    k * logPot μ g z = k * log 2 - 2*(∫ u in Ioi 0, k*masses μ g z u) := by
  rcases Nat.eq_zero_or_pos k with e|p
  · simp [e]
  have v : Profile C (masses μ g z) := by
    refine ⟨(monotone_mass _ _ _).measurable,fun u hu => ⟨measureReal_nonneg,?_⟩⟩
    have one : (1:ℝ) ≤ k := by exact_mod_cast p
    exact (le_mul_of_one_le_left measureReal_nonneg one).trans (h.box u hu).2
  rw [(layer v mg box hz).2,integral_const_mul]
  ring

def actual (k m : ℕ) (μ ν : Measure ℝ) (z : ℂ) :=
  k * logPot μ axis z + m * logPot ν chart z

def Small (k m : ℕ) (μ ν : Measure ℝ) (C : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ r : ℝ, 0 < r → r ≤ 2 →
    k*μ.real (disk axis z r) + m*ν.real (disk chart z r) ≤ C*√r

theorem Small.profile (h : Small k m μ ν C) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Profile (C*√2) (combined k m (masses μ axis) (masses ν chart) z) := by
  have x := (monotone_mass μ axis z).measurable
  have y := (monotone_mass ν chart z).measurable
  refine ⟨(measurable_const.mul x).add (measurable_const.mul y),fun u hu => ?_⟩
  have e : radius u ≤ 2 :=
    mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have q := h z hz _ (rpos u) e
  rw [radius,show -2*u = -u + -u by ring,exp_add,← sq,
    sqrt_mul (by norm_num),sqrt_sq (exp_pos _).le,← mul_assoc] at q
  refine ⟨?_,by simpa only [combined,masses,radius,show -2*u = -u + -u by ring,exp_add,sq] using q⟩
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)

theorem actual_eq (h : Small k m μ ν C) (box : ∀ᵐ x ∂μ, ‖axis x‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    P k m (masses μ axis) (masses ν chart) z = actual k m μ ν z := by
  have w := h.profile z hz
  have l : Profile (C*√2) (fun u => k*masses μ axis z u) := by
    refine ⟨measurable_const.mul (monotone_mass _ _ _).measurable,fun u hu =>
      ⟨mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg,?_⟩⟩
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (show
      0 ≤ masses ν chart z u from measureReal_nonneg))) (w.box u hu).2
  have r : Profile (C*√2) (fun u => m*masses ν chart z u) := by
    refine ⟨measurable_const.mul (monotone_mass _ _ _).measurable,fun u hu =>
      ⟨mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg,?_⟩⟩
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) (show
      0 ≤ masses μ axis z u from measureReal_nonneg))) (w.box u hu).2
  have mg : Measurable chart := by
    have e : chart = fun x => (((1-x^2)/(1+x^2):ℝ):ℂ) + (((2*x)/(1+x^2):ℝ):ℂ)*Complex.I := by
      funext x
      exact (Complex.re_add_im (chart x)).symm
    rw [e]
    fun_prop
  rw [P,reference,actual,weighted l (by unfold axis; fun_prop) box hz,
    weighted r mg (Filter.Eventually.of_forall fun i => (on_circle i).le) hz]
  unfold combined
  rw [integral_add l.int r.int,Nat.cast_add]
  ring

#print axioms Small.profile
#print axioms actual_eq
end
end Passive.Nodes
