import Passive.NodeFactors

namespace Passive.Nodes
noncomputable section
open MeasureTheory Real Set Arc Rates Long Filter
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b C A B : ℝ} {n k m : ℕ}

structure Balance (a b : ℝ) (k m : ℕ) (μ ν : Measure ℝ) (C A B : ℝ) : Prop where
  box : ∀ᵐ x ∂μ, x ∈ Icc a b
  pos : 0 ≤ C
  small : Small k m μ ν C
  line : ∀ t ∈ Icc a b, actual k m μ ν (axis t) = A
  circle : ∀ θ, actual k m μ ν (unitCircle θ) ≤ B
  touch : ∀ x, supported ν x → B ≤ actual k m μ ν (chart x)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Balance.scale (g : Balance a b k m μ ν C A B) (i : ℕ) :
    Balance a b (K k i) (K m i) μ ν (((i:ℝ)+1)*C) (((i:ℝ)+1)*A) (((i:ℝ)+1)*B) := by
  have e (z) : actual (K k i) (K m i) μ ν z = ((i:ℝ)+1) * actual k m μ ν z := by
    unfold actual K
    push_cast
    ring
  have p := g.pos
  refine ⟨g.box,by positivity,?_,?_,?_,?_⟩
  · intro z hz r hr hu
    have h := mul_le_mul_of_nonneg_left (g.small z hz r hr hu)
      (by positivity : (0:ℝ) ≤ i+1)
    unfold K
    push_cast
    linarith
  · intro t ht
    rw [e,g.line t ht]
  · intro θ
    rw [e]
    exact mul_le_mul_of_nonneg_left (g.circle θ) (by positivity)
  · intro x hx
    rw [e]
    exact mul_le_mul_of_nonneg_left (g.touch x hx) (by positivity)

def penalty (C : ℝ) (i : ℕ) := loss ((((i:ℝ)+1)*C)*√2)
theorem penalty_pos (hc : 0 ≤ C) (i : ℕ) : 0 < penalty C i := by
  unfold penalty loss
  positivity

theorem sandwich (lo : 0 ≤ a) (hi : b ≤ 1/4) (g : Balance a b k m μ ν C A B) (i : ℕ) :
    let W := best (Icc a b) (K k i) (N k m i)
    let R := exp (((i:ℝ)+1)*(A-B))
    0 ≤ W ∧ R ≤ W * (((K k i:ℝ)+1)*penalty C i) ∧
      W ≤ R * (((K m i:ℝ)+1)*(N k m i:ℝ)*penalty C i) := by
  have u := g.scale i
  have h := theorem16_measure (n := N k m i) rfl lo hi u.box u.pos u.small u.line u.circle u.touch
  rw [← mul_sub] at h
  have p := penalty_pos g.pos i
  have f : 1 ≤ (N k m i:ℝ) := by exact_mod_cast (show 1 ≤ N k m i by unfold N; omega)
  have r := (div_le_iff₀ (show 0 < ((K k i:ℝ)+1)*penalty C i by positivity)).mp h.1
  refine ⟨le_trans (div_nonneg (exp_pos _).le (mul_nonneg (by positivity) p.le)) h.1,r,?_⟩
  apply (h.2.1.trans h.2.2).trans
  have t : √(N k m i:ℝ) ≤ (N k m i:ℝ) := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) (N k m i))]
  unfold penalty at *
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t
    (mul_nonneg (exp_pos _).le p.le)) (by positivity))
  exact le_of_eq (by ring)

theorem identify (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hk : 0 < k)
    (g : Balance a b k m μ ν C A B) :
    A-B = -(k:ℝ)*Q a b ((k:ℝ)/(k+m:ℕ)) := by
  have q := rate_best lo ab hi hk m
  have r := exponential hk (A-B)
  have l := mult_one (plus_one hk k) (factor_rate hk g.pos) (fun _ => by positivity)
    (fun i => (penalty_pos g.pos i).le)
  have u := mult_one (mult_one (plus_one hk m) (array hk m) (fun _ => by positivity)
    (fun _ => by positivity)) (factor_rate hk g.pos) (fun _ => by positivity)
    (fun i => (penalty_pos g.pos i).le)
  have t := product q l (fun i => (sandwich lo hi g i).1)
    (fun i => mul_nonneg (by positivity) (penalty_pos g.pos i).le)
  have s := product r u (fun _ => (exp_pos _).le)
    (fun i => mul_nonneg (by positivity) (penalty_pos g.pos i).le)
  rw [mul_one] at t s
  have e : exp ((A-B)/k) = exp (-Q a b ((k:ℝ)/(k+m:ℕ))) := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' r t fun i => rpow_le_rpow (exp_pos _).le
        (sandwich lo hi g i).2.1 (by positivity)
    · exact le_of_tendsto_of_tendsto' q s fun i => rpow_le_rpow (sandwich lo hi g i).1
        (sandwich lo hi g i).2.2 (by positivity)
  have id := (div_eq_iff (by positivity : (k:ℝ) ≠ 0)).mp (exp_injective e)
  linarith

theorem theorem16 (hn : n = k+1+m) (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : 0 < k) (g : Balance a b k m μ ν C A B) :
    let R := exp (-(k:ℝ)*Q a b ((k:ℝ)/(k+m:ℕ)))
    let T := loss (C*√2)
    R/(((k:ℝ)+1)*T) ≤ best (Icc a b) k n ∧
    best (Icc a b) k n ≤ fixed (Icc a b) n (mid μ k) ∧
    fixed (Icc a b) n (mid μ k) ≤ ((m:ℝ)+1)*(√(n:ℝ)*(R*T)) := by
  have h := theorem16_measure hn lo hi g.box g.pos g.small g.line g.circle g.touch
  rwa [identify lo ab hi hk g] at h

#print axioms identify
#print axioms theorem16
end
end Passive.Nodes
