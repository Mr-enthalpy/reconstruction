import Passive.DiskDensity
import Passive.DiskDefect

namespace Passive.Ellipse.Segment
noncomputable section
open MeasureTheory Charge
variable (I : Segment 0) {t : ℝ}

theorem diskF : F I.a I.b = ovalF I.a I.b 0 := by
  have e : Oval.outer 0 = arcY := by ext x; simp [Oval.outer,Oval.stretch]
  rw [ovalF,e,F]

theorem disk_lower (l : 0 ≤ t) (u : t ≤ 1) :
    t^2*I.rim.V ≤ F I.a I.b t := by
  rw [I.diskF,Rim.V,← I.disk_cost]
  exact I.floor l u

theorem mass_bound (l : 0 < t) (u : t < 1)
    (eq : F I.a I.b t = t^2*I.rim.V) : t*I.rim.threshold ≤ 1 := by
  obtain ⟨p,U,V,W,j,h⟩ := oval_masses I.low.left I.ab (by linarith [I.high.right]) I.low.lo
    (by linarith [I.low.hi]) l.le u.le
  let μ := I.innerLaw p.1
  have a (n : ℕ) : I.raw μ n ≤ U := by
    rw [show μ = I.innerLaw p.1 from rfl,← I.inner_part]
    exact (h n).1
  have b : I.coupling μ p.2 ≤ V := by
    obtain ⟨n,_,k⟩ := far_cap 0
    rw [show μ = I.innerLaw p.1 from rfl,← I.cross_part _ _ k]
    exact (h n).2.1
  have c (n : ℕ) : exterior 0 p.2 n ≤ W := by
    rw [← outer_part p.2 n]
    exact (h n).2.2
  have g : Ellipse.feasible I.oval (U + I.correction μ) :=
    ⟨μ,inferInstance,(I.split_iff μ _).mpr fun n => add_le_add (a n) le_rfl⟩
  have d := I.energy_floor μ p.2 t c
  have m : t^2*infimum I.oval ≤ t^2*(U + I.correction μ) := mul_le_mul_of_nonneg_left (Ellipse.lower _ g) (sq_nonneg t)
  have v := mul_le_mul_of_nonneg_left b
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) l.le) (sub_nonneg.mpr u.le))
  rw [I.diskF,← j,mix] at eq
  rw [I.disk_cost] at m
  change t^2*I.rim.V ≤ _ at m
  have r : U + I.correction μ ≤ I.rim.V := by
    apply le_of_mul_le_mul_left _ (pow_pos l 2)
    linarith
  have y : I.rim.minimizing μ := by
    have i := (I.split_iff μ I.rim.V).mpr fun n => (add_le_add (a n) le_rfl).trans r
    rw [I.disk_cost] at i
    exact i
  rw [← @Rim.peak_formula I.rim I.small_radius μ (I.prob p.1) y]
  exact I.sharp_floor μ p.2 l.le u c (by linarith)

theorem mass_attain (l : 0 ≤ t) (u : t < 1) (q : t*I.rim.threshold ≤ 1) :
    F I.a I.b t = t^2*I.rim.V := by
  refine le_antisymm ?_ (I.disk_lower l u.le)
  rw [I.diskF]
  obtain ⟨ρ,v⟩ := @lift_law 0 I I.rim.chosen I.rim.chosen_prob
  have a : I.rim.minimizing (I.innerLaw ρ) := by rw [v]; exact I.rim.chosen_min
  rw [← @Rim.peak_formula I.rim I.small_radius (I.innerLaw ρ) (I.prob ρ) a] at q
  obtain ⟨ν,g⟩ := I.disk_balance (I.innerLaw ρ) l u q
  obtain ⟨W,c,d⟩ := I.sharp_match (I.innerLaw ρ) ν u g
  have h : ∀ n, (∫ z, I.oval n z ∂(I.innerLaw ρ).prod (I.innerLaw ρ)) ≤ I.rim.V := by
    rw [I.disk_cost]; exact a
  apply optimal
  refine ⟨(ρ,ν),fun n => ?_⟩
  obtain ⟨m,k,j⟩ := far_cap n
  apply (cost_mono _ _ l (by linarith) (ρ,ν) k).trans
  change mix t (part _ _ m (ρ,ρ)) (part _ _ m (ρ,ν)) (part _ _ m (ν,ν)) ≤ _
  rw [I.inner_part,I.cross_part _ _ j,outer_part,mix]
  have a := mul_le_mul_of_nonneg_left ((I.split_iff (I.innerLaw ρ) I.rim.V).mp h m) (sq_nonneg t)
  have b : exterior 0 ν m ≤ W := c m
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (1-t))]

theorem mass_iff (l : 0 < t) (u : t < 1) :
    F I.a I.b t = t^2*I.rim.V ↔ t*I.rim.threshold ≤ 1 :=
  ⟨I.mass_bound l u,I.mass_attain l.le u⟩

#print axioms mass_iff
end
end Passive.Ellipse.Segment
