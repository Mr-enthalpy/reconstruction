import Passive.Evaluation
import Passive.GramWidth
import Mathlib.MeasureTheory.Function.L2Space

/-! The covariance is the actual uniform angle integral. Span in cosine
modes is used only for point evaluation, never to choose the readout. -/
namespace Passive.Arc
noncomputable section
open Real Sensor Principal Cosine MeasureTheory
variable {n k : ℕ} {f : ℝ → Space n} {a b l u : ℝ}

def gram (h : Continuous f) : Space n →ₗ[ℝ] Space n where
  toFun p := π⁻¹ • ∫ θ in (0:ℝ)..π, inner ℝ (f θ) p • f θ
  map_add' p q := by
    simp_rw [inner_add_right,add_smul]
    rw [intervalIntegral.integral_add
      ((h.inner continuous_const).smul h |>.intervalIntegrable _ _)
      ((h.inner continuous_const).smul h |>.intervalIntegrable _ _),smul_add]
  map_smul' c p := by
    simp only [real_inner_smul_right,mul_smul,intervalIntegral.integral_smul,
      RingHom.id_apply]
    rw [smul_comm]

theorem test (h : Continuous f) (p q : Space n) :
    inner ℝ p (gram h q) = avg (fun θ => inner ℝ (f θ) q * inner ℝ (f θ) p) := by
  have v : IntegrableOn (fun θ => inner ℝ (f θ) q • f θ)
      (Set.Ioc 0 π) volume :=
    ((h.inner continuous_const).smul h).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change inner ℝ p (π⁻¹ • ∫ θ in (0:ℝ)..π, inner ℝ (f θ) q • f θ) = _
  unfold avg
  rw [real_inner_smul_right,intervalIntegral.integral_of_le pi_pos.le,
    ← integral_inner v p,intervalIntegral.integral_of_le pi_pos.le,div_eq_inv_mul]
  simp_rw [real_inner_smul_right,real_inner_comm _ p]

theorem symmetric (h : Continuous f) : (gram h).IsSymmetric := by
  intro p q
  rw [real_inner_comm q,test,test]
  simp_rw [mul_comm (inner ℝ _ p)]

def point (a b θ : ℝ) := (a+b)/2 + (b-a)/2*cos θ

theorem inside (ab : a < b) (θ : ℝ) : point a b θ ∈ Set.Icc a b := by
  unfold point
  constructor <;> nlinarith [neg_one_le_cos θ, cos_le_one θ]

theorem covers (ab : a < b) (t : Set.Icc a b) : ∃ θ, point a b θ = t.val := by
  have d := sub_pos.mpr ab
  let x := (2*t.val-(a+b))/(b-a)
  have lo : -1 ≤ x := (le_div_iff₀ d).mpr (by linarith [t.property.1])
  have hi : x ≤ 1 := (div_le_iff₀ d).mpr (by linarith [t.property.2])
  refine ⟨arccos x,?_⟩
  rw [point,cos_arccos lo hi]
  unfold x
  field_simp
  ring

def sample (ab : a < b) (θ : ℝ) : Set.Icc a b := ⟨point a b θ,inside ab θ⟩

structure Model (n : ℕ) (a b : ℝ) where
  ab : a < b
  P : Set.Icc a b → Space n
  cont : Continuous (fun θ => P (sample ab θ))
  series : ∀ p : Space n, Series n (fun θ => inner ℝ (P (sample ab θ)) p)

namespace Model
variable (M : Model n a b)

def eigen (hk : k < n) := values (symmetric M.cont) ⟨k,hk⟩

theorem eval (hn : 0 < n) (p : Space n) (t : Set.Icc a b) :
    (inner ℝ (M.P t) p)^2 ≤ (2*(n:ℝ)-1) * inner ℝ p (gram M.cont p) := by
  obtain ⟨θ,hθ⟩ := covers M.ab t
  have h : sample M.ab θ = t := Subtype.ext hθ
  rw [test]
  simpa only [h,pow_two] using evaluation hn (M.series p) θ

theorem mean (p : Space n) (e : ℝ) (bound : ∀ t, |inner ℝ (M.P t) p| ≤ e) :
    inner ℝ p (gram M.cont p) ≤ e^2 := by
  rw [test, ← avg_const (e^2)]
  apply avg_le ((M.series p).cont.mul (M.series p).cont) continuous_const
  intro θ
  rw [← pow_two]
  simpa only [sq_abs] using
    (pow_le_pow_left₀ (abs_nonneg _) (bound (sample M.ab θ)) 2)

theorem scaled (hk : k < n) (s : Set.Icc a b → ℝ)
    (hl : 0 < l) (hu : 0 < u) (sc : ∀ t, l ≤ s t ∧ s t ≤ u) :
    √(M.eigen hk) / u ≤ radius k M.P s ∧
      radius k M.P s ≤ √(2*(n:ℝ)-1) * √(M.eigen hk) / l := by
  have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact comparison (symmetric M.cont) hk hl hu sc (by linarith : 0 ≤ 2*(n:ℝ)-1)
    M.mean (M.eval (by omega))

theorem equation4 (hk : k < n) :
    √(M.eigen hk) ≤ radius k M.P (fun _ => 1) ∧
      radius k M.P (fun _ => 1) ≤ √(2*(n:ℝ)-1) * √(M.eigen hk) := by
  simpa using M.scaled hk (fun _ => 1) one_pos one_pos (fun _ => ⟨le_rfl,le_rfl⟩)

#print axioms eval
#print axioms equation4
end Model
end
end Passive.Arc
