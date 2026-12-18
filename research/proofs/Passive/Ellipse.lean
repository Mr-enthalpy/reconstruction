import Passive.ArcBound

/-! Orthogonal polynomials for the angular law on a Joukowski ellipse.
The degree-zero trace equals two and receives its own normalization. -/
namespace Passive.Oval
noncomputable section
open Arc MeasureTheory Real Finset Polynomial
open scoped ComplexConjugate

def curve (η θ : ℝ) := unitCircle θ + (η:ℂ) * conj (unitCircle θ)
def traceP (η : ℝ) : ℕ → ℝ[X]
  | 0 => 2
  | 1 => X
  | j+2 => X * traceP η (j+1) - C η * traceP η j

def mass (η : ℝ) (j : ℕ) := 1 + (η^j)^2 + if j = 0 then 2 else 0
def scale (η : ℝ) (j : ℕ) := (√(mass η j))⁻¹
def wave (η : ℝ) (j : ℕ) (θ : ℝ) : ℂ :=
  unitCircle θ ^ j + (η:ℂ)^j * conj (unitCircle θ ^ j)
def normalized (η : ℝ) (j : ℕ) (θ : ℝ) := (scale η j:ℂ) * wave η j θ

theorem mass_pos (η : ℝ) (j : ℕ) : 0 < mass η j := by
  unfold mass
  split <;> positivity

theorem cancel (η : ℝ) (j : ℕ) : (scale η j)^2 * mass η j = 1 := by
  rw [scale,inv_pow,sq_sqrt (mass_pos _ _).le,inv_mul_cancel₀ (mass_pos _ _).ne']

theorem degree (η : ℝ) (j : ℕ) : (traceP η j).natDegree ≤ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [traceP]
    | 1 => simp [traceP]
    | j+2 =>
      rw [traceP]
      apply (natDegree_sub_le ..).trans
      apply max_le
      · exact natDegree_mul_le.trans (by rw [natDegree_X]; have := ih (j+1) (by omega); omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C]; have := ih j (by omega); omega)

theorem product_one (θ : ℝ) : unitCircle θ * conj (unitCircle θ) = 1 := by
  simp [unitCircle,map_ofNat,← Complex.exp_conj,← Complex.exp_add]

theorem on_curve (η : ℝ) (j : ℕ) (θ : ℝ) :
    (traceP η j).eval₂ Complex.ofRealHom (curve η θ) = wave η j θ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [traceP,wave]; norm_num
    | 1 => simp [traceP,wave,curve]
    | j+2 =>
      rw [traceP,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_X,eval₂_C,ih (j+1) (by omega),
        ih j (by omega)]
      simp only [show Complex.ofRealHom η = (η:ℂ) from rfl,wave,curve,map_pow,map_mul,pow_succ]
      linear_combination ((unitCircle θ)^j * (η:ℂ) +
        (η:ℂ)^j * conj (unitCircle θ)^j * (η:ℂ)) * product_one θ

theorem bound (η : ℝ) (j : ℕ) (θ : ℝ) : ‖normalized η j θ‖^2 ≤ 2 := by
  have e : ‖unitCircle θ‖ = 1 := by simp [unitCircle,Complex.norm_exp]
  have g := norm_add_le (unitCircle θ ^ j) ((η:ℂ)^j * conj (unitCircle θ ^ j))
  simp only [norm_mul,RCLike.norm_conj,norm_pow,e,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,← abs_pow] at g
  have h : ‖wave η j θ‖^2 ≤ 2*mass η j := by
    apply (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
    have q := sq_nonneg (1-|η^j|)
    rw [sub_sq,sq_abs] at q
    unfold mass
    split <;> nlinarith [sq_abs (η^j)]
  rw [normalized,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [mul_left_comm, cancel, mul_one]

theorem dc (j k : ℕ) :
    (∫ θ, unitCircle θ ^ j * unitCircle θ ^ k ∂law) = if j+k = 0 then 1 else 0 := by
  simpa only [pow_zero,map_one,mul_one,pow_add] using circle_pair (j+k) 0

theorem trace_pair (η : ℝ) (j k : ℕ) :
    (∫ θ, wave η j θ * conj (wave η k θ) ∂law) =
      if j = k then (mass η j : ℂ) else 0 := by
  have eq (θ : ℝ) : wave η j θ * conj (wave η k θ) =
      unitCircle θ ^ j * conj (unitCircle θ ^ k) +
      (η:ℂ)^k * (unitCircle θ ^ j * unitCircle θ ^ k) +
      (η:ℂ)^j * conj (unitCircle θ ^ j * unitCircle θ ^ k) +
      (η:ℂ)^(j+k) * (unitCircle θ ^ k * conj (unitCircle θ ^ j)) := by
    simp only [wave,map_add,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply,pow_add]
    ring
  simp_rw [eq]
  rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_conj,circle_pair,circle_pair,dc]
  · by_cases h : j = k
    · subst k
      by_cases g : j = 0
      · subst j; norm_num [mass]
      · simp [g,mass,pow_add]; ring
    · have g : j+k ≠ 0 := by omega
      rw [if_neg h,if_neg (Ne.symm h),if_neg g]; simp [h]
  all_goals apply law_integrable; unfold unitCircle; fun_prop

theorem ortho (η : ℝ) (j k : ℕ) :
    (∫ θ, normalized η j θ * conj (normalized η k θ) ∂law) =
      if j = k then 1 else 0 := by
  have e (θ : ℝ) : normalized η j θ * conj (normalized η k θ) =
      ((scale η j * scale η k:ℝ):ℂ) * (wave η j θ * conj (wave η k θ)) := by
    rw [normalized,normalized,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul,trace_pair]
  split
  · subst k
    rw [← Complex.ofReal_mul,← sq,cancel,Complex.ofReal_one]
  · exact mul_zero _

#print axioms on_curve
#print axioms ortho
#print axioms bound
end
end Passive.Oval
