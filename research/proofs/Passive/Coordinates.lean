import Passive.Separation
import Mathlib.Tactic.FieldSimp

namespace Passive.Coherent
noncomputable section

def phase (s q : ℝ) := q/(1+s*q)
def alpha (s η q : ℝ) := (η-s*q)/(1+s*q)
def beta (s l η q : ℝ) := (1+l*η)/(1+s*q)
def gamma (s r q : ℝ) := r*q/(1+s*q)
def weight (s r l : ℝ) := r+(1-l)*|s|

theorem positive {s q : ℝ} (hm : |s| ≤ 1) {η : ℝ} (hη : η ≤ 1/64)
    (hq : q^2 ≤ η) : 0 < 1+s*q := by
  have a := abs_le.mp hm
  nlinarith [sq_nonneg (s+q)]

/-- Pointwise operator equality, retaining the interference term.
C is the cross coefficient before multiplication by twice the phase. -/
theorem equation38 {s η q r S L G C T : ℝ} (hp : 0 < 1+s*q) (hn : 0 ≤ η)
    (cross : 2*C = s*(S-L)+r*T) (l t : ℝ) :
    (S+η*L+(1+l*η)*t*G+2*q*C)/(1+η) =
    (S+alpha s η q*L+beta s l η q*t*G+gamma s r q*T)/(1+alpha s η q) := by
  have ha : 1+alpha s η q = (1+η)/(1+s*q) := by
    unfold alpha; field_simp; ring
  have h : 1+η ≠ 0 := by linarith
  rw [ha]
  unfold alpha beta gamma
  field_simp
  have e : 1+q*s ≠ 0 := by rw [mul_comm q s]; exact hp.ne'
  simp only [mul_add,mul_div_cancel₀ _ e]
  linarith [congrArg (fun x => q*x) cross]

theorem plane {s q : ℝ} (hp : 0 < 1+s*q) (l η r : ℝ) :
    beta s l η q = 1+l*alpha s η q-(1-l)*s*phase s q ∧
    gamma s r q = r*phase s q := by
  unfold beta alpha gamma phase
  constructor <;> field_simp
  ring

/-- A two-coordinate metric valid also when the phase coordinate collapses. -/
theorem metric {l r : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hr : 0 ≤ r)
    (s A Q : ℝ) :
    let D := size A (l*A-(1-l)*s*Q) (r*Q)
    let P := max |A| (weight s r l * |Q|)
    P ≤ 3*D ∧ D ≤ 2*P := by
  have e : weight s r l * |Q| = |r*Q| + |(1-l)*s*Q| := by
    simp only [weight,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hu)]
    ring
  have a : |l*A| ≤ |A| := by
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  let B := l*A-(1-l)*s*Q
  let D := size A B (r*Q)
  let P := max |A| (weight s r l * |Q|)
  have ad : |A| ≤ D := le_max_left _ _
  have bd : |B| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have gd : |r*Q| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have ap : |A| ≤ P := le_max_left _ _
  have gp : |r*Q| + |(1-l)*s*Q| ≤ P := e ▸ (le_max_right |A| (weight s r l * |Q|))
  change P ≤ 3*D ∧ D ≤ 2*P
  have dp := (abs_nonneg _).trans ad
  have pp := (abs_nonneg _).trans ap
  constructor
  · have b : |(1-l)*s*Q| ≤ |l*A| + |B| := by
      have x := abs_sub (l*A) B
      rw [show l*A-B=(1-l)*s*Q by unfold B;ring] at x
      exact x
    apply max_le
    · linarith
    · rw [e]; linarith
  · have b : |B| ≤ |l*A| + |(1-l)*s*Q| := abs_sub _ _
    exact max_le (by linarith) (max_le (by linarith [abs_nonneg (r*Q)])
      (by linarith [abs_nonneg ((1-l)*s*Q)]))

theorem pair_metric {s q q' l r : ℝ} (hp : 0 < 1+s*q) (hp' : 0 < 1+s*q')
    (hl : 0 ≤ l) (hu : l ≤ 1) (hr : 0 ≤ r) (η η' : ℝ) :
    let A := alpha s η q - alpha s η' q'
    let D := size A (beta s l η q-beta s l η' q') (gamma s r q-gamma s r q')
    let P := max |A| (weight s r l * |phase s q-phase s q'|)
    P ≤ 3*D ∧ D ≤ 2*P := by
  have v := plane hp l η r
  have w := plane hp' l η' r
  have b : beta s l η q-beta s l η' q' =
      l*(alpha s η q-alpha s η' q')-(1-l)*s*(phase s q-phase s q') := by
    rw [v.1,w.1]; ring
  have g : gamma s r q-gamma s r q' = r*(phase s q-phase s q') := by rw [v.2,w.2]; ring
  simp only [b,g]
  exact metric hl hu hr s _ _

#print axioms equation38
#print axioms positive
#print axioms pair_metric
end
end Passive.Coherent
