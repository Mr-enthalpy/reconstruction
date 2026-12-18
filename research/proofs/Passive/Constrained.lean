import Passive.WeakCompact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The singular kernel is represented by all finite caps simultaneously.
This keeps atoms out of the real-valued log at zero. -/
namespace Passive.Charge
noncomputable section
open MeasureTheory Filter Topology Real

def cap (m : ℕ) (z w : ℂ) := -log (max (exp (-(m:ℝ))) ‖z-w‖)

theorem cap_mono (z w : ℂ) : Monotone (fun m => cap m z w) := by
  intro m n h
  apply neg_le_neg
  exact log_le_log ((exp_pos _).trans_le (le_max_left ..))
    (max_le_max (exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h))) le_rfl)

@[simp] theorem self (m : ℕ) (z : ℂ) : cap m z z = m := by
  simp [cap,max_eq_left (exp_pos _).le]

def mix (t u v w : ℝ) := t^2*u + (2*t*(1-t))*v + (1-t)^2*w

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (x y : C(X, ℂ))

abbrev Laws (X : Type) [MeasurableSpace X] := ProbabilityMeasure X × ProbabilityMeasure X

def kernel (m : ℕ) : BoundedContinuousFunction (X × X) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p : X × X => cap m (x p.1) (y p.2),by
      unfold cap
      exact (Continuous.log (by fun_prop) (fun _ =>
        ne_of_gt ((exp_pos _).trans_le (le_max_left ..)))).neg⟩

def part (m : ℕ) (p : Laws X) :=
  ∫ r, kernel x y m r ∂(p.1.prod p.2 : Measure (X × X))

theorem continuous_part (m : ℕ) : Continuous (part x y m) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (kernel x y m)).comp
    ProbabilityMeasure.continuous_prod

theorem part_mono (p : Laws X) : Monotone (fun m => part x y m p) := by
  intro i j h
  apply integral_mono ((kernel x y i).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((kernel x y j).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  intro r
  exact cap_mono _ _ h

def cost (t : ℝ) (m : ℕ) (p : Laws X) :=
  mix t (part x x m (p.1,p.1)) (part x y m p) (part y y m (p.2,p.2))

theorem continuous_cost (m : ℕ) :
    Continuous fun a : ℝ × Laws X => cost x y a.1 m a.2 := by
  unfold cost mix
  have c := continuous_part x y m
  have u := continuous_part x x m
  have w := continuous_part y y m
  fun_prop

variable {t : ℝ}

theorem cost_mono (ht : 0 ≤ t) (hu : t ≤ 1) (p : Laws X) :
    Monotone (fun m => cost x y t m p) := by
  intro i j h
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (part_mono x x _ h) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (part_mono x y _ h)
      (mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr hu))))
    (mul_le_mul_of_nonneg_left (part_mono y y _ h) (sq_nonneg _))

def feasible (t B : ℝ) := ∃ p : Laws X, ∀ m, cost x y t m p ≤ B

theorem simultaneous (ht : 0 ≤ t) (hu : t ≤ 1) (B : ℝ) :
    feasible x y t B ↔ ∀ m, ∃ p : Laws X, cost x y t m p ≤ B := by
  constructor
  · rintro ⟨p,hp⟩ m
    exact ⟨p,hp m⟩
  intro h
  letI : CompactSpace (ProbabilityMeasure X) := weak_compact
  let s := fun m => {p : Laws X | cost x y t m p ≤ B}
  have closed (m : ℕ) : IsClosed (s m) :=
    isClosed_le ((continuous_cost x y m).comp (continuous_const.prodMk continuous_id))
      continuous_const
  have step (m : ℕ) : s (m+1) ⊆ s m :=
    fun p hp => (cost_mono x y ht hu p (Nat.le_succ m)).trans hp
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s step h
    (closed 0).isCompact closed
  have q := Set.mem_iInter.mp hp
  exact ⟨p,q⟩

def minimum (t : ℝ) := sInf {B | feasible x y t B}

theorem attained {B : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hb : feasible x y t B) :
    feasible x y t (minimum x y t) := by
  letI : CompactSpace (ProbabilityMeasure X) := weak_compact
  apply (simultaneous x y ht hu _).mpr
  intro m
  let p := Classical.choose hb
  have cont : Continuous (cost x y t m) :=
    (continuous_cost x y m).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,_,h⟩ := isCompact_univ.exists_isMinOn ⟨p,Set.mem_univ p⟩ cont.continuousOn
  refine ⟨u,le_csInf (s := {r | feasible x y t r}) ⟨B,hb⟩ ?_⟩
  rintro b ⟨q,hq⟩
  exact (h (Set.mem_univ q)).trans (hq m)

theorem optimal {B : ℝ} (hb : feasible x y t B) : minimum x y t ≤ B := by
  letI : CompactSpace (ProbabilityMeasure X) := weak_compact
  have cont : Continuous (cost x y t 0) :=
    (continuous_cost x y 0).comp (continuous_const.prodMk continuous_id)
  obtain ⟨l,h⟩ := (isCompact_range cont).bddBelow
  apply csInf_le (s := {r | feasible x y t r}) _ hb
  refine ⟨l,?_⟩
  rintro b ⟨q,hq⟩
  exact (h (Set.mem_range_self q)).trans (hq 0)

#print axioms simultaneous
#print axioms attained
#print axioms optimal
end
end Passive.Charge
