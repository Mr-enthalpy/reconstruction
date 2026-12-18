import Passive.NodeQuantiles

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set

def chart (x : ℝ) : ℂ := ⟨(1-x^2)/(1+x^2), 2*x/(1+x^2)⟩
def axis (x : ℝ) : ℂ := -(x:ℂ)
def disk (g : ℝ → ℂ) (z : ℂ) (r : ℝ) := {x | ‖z-g x‖ ≤ r}
def masses (μ : Measure ℝ) (g : ℝ → ℂ) : Balls :=
  fun z u => μ.real (disk g z (radius u))

theorem quadratic (a b c : ℝ) (s : Set ℝ)
    (e : ∀ x, x ∈ s ↔ a*x^2+b*x+c ≤ 0) :
    OrdConnected s ∨ OrdConnected sᶜ := by
  have eq (x y z : ℝ) :
      (y-z)*(a*x^2+b*x+c)+(z-x)*(a*y^2+b*y+c) =
        (y-x)*(a*z^2+b*z+c)+a*(y-x)*(z-x)*(y-z) := by ring
  rcases le_total 0 a with h|h
  · left
    constructor
    intro x hx y hy z hz
    rw [e] at hx hy ⊢
    obtain ⟨l,r⟩ := hz
    rcases (l.trans r).eq_or_lt with u|u
    · have j : z = x := le_antisymm (r.trans u.ge) l
      rwa [j]
    have m := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r) hx
    have n := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) hy
    have g : 0 ≤ a*(y-x)*(z-x)*(y-z) :=
      mul_nonneg (mul_nonneg (mul_nonneg h (sub_nonneg.mpr u.le)) (sub_nonneg.mpr l))
        (sub_nonneg.mpr r)
    exact nonpos_of_mul_nonpos_right (by linarith [eq x y z]) (sub_pos.mpr u)
  · right
    constructor
    intro x hx y hy z hz
    simp only [mem_compl_iff,e,not_le] at hx hy ⊢
    obtain ⟨l,r⟩ := hz
    rcases l.eq_or_lt with u|u
    · rwa [← u]
    have m := mul_nonneg (sub_nonneg.mpr r) hx.le
    have n := mul_pos (sub_pos.mpr u) hy
    have g : a*(y-x)*(z-x)*(y-z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (l.trans r))) (sub_nonneg.mpr l))
          (sub_nonneg.mpr r)
    exact pos_of_mul_pos_right (by linarith [eq x y z]) (sub_nonneg.mpr (l.trans r))

theorem on_circle (x : ℝ) : ‖chart x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  unfold chart
  dsimp only
  field_simp
  ring

theorem axis_cut (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    OrdConnected (disk axis z r) ∨ OrdConnected (disk axis z r)ᶜ := by
  apply quadratic 1 (2*z.re) (z.re^2+z.im^2-r^2)
  intro x
  change ‖z-(-(x:ℂ))‖ ≤ r ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) hr,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [sub_neg_eq_add,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

theorem circle_cut (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    OrdConnected (disk chart z r) ∨ OrdConnected (disk chart z r)ᶜ := by
  let t := z.re^2+z.im^2+1-r^2
  apply quadratic (t+2*z.re) (-4*z.im) (t-2*z.re)
  intro x
  change ‖z-chart x‖ ≤ r ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) hr,← sub_nonpos,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  have e : ((z.re-(chart x).re)*(z.re-(chart x).re)+
      (z.im-(chart x).im)*(z.im-(chart x).im)-r^2)*(1+x^2) =
      (t+2*z.re)*x^2+(-4*z.im)*x+(t-2*z.re) := by
    unfold chart t
    dsimp only
    field_simp
    ring
  rw [← e]
  exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h (by positivity),
    fun h => nonpos_of_mul_nonpos_left h (by positivity)⟩

theorem quantile_sample (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {g : ℝ → ℂ} (cuts : ∀ z r, 0 ≤ r → OrdConnected (disk g z r) ∨ OrdConnected (disk g z r)ᶜ) :
    sampled (fun i => g (mid μ n i)) (masses μ g) := by
  intro z _ u _
  have h := (constructed μ n).1.cut (cuts z _ (rpos u).le)
  have eq : hits (disk g z (radius u)) (mid μ n) =
      fun i => if ‖z-g (mid μ n i)‖ ≤ radius u then (1:ℝ) else 0 := by
    funext i
    by_cases p : ‖z-g (mid μ n i)‖ ≤ radius u <;> simp [hits,indicator,disk,p]
  rw [eq] at h
  exact h

#print axioms circle_cut
#print axioms quantile_sample
end
end Passive.Nodes
