import Passive.Toeplitz.ToeplitzScale

namespace Passive.Toeplitz.Gauge
noncomputable section
open Real Ray
variable (G : Gauge) {τ δ : ℝ} {x z : ℂ} {k : ℕ}

def region (τ : ℝ) := {x | G.ρ x < 1-τ}

theorem opened (τ : ℝ) : IsOpen (G.region τ) := isOpen_lt G.cont continuous_const

theorem bounded (h : 0 ≤ τ) : Bornology.IsBounded (G.region τ) := by
  apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := G.R)).subset
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  change G.ρ z < 1-τ at hz
  exact (G.bound z).trans (mul_le_of_le_one_right G.rp.le (by linarith))

theorem closed (h : x ∈ closure (G.region τ)) : G.ρ x ≤ 1-τ :=
  closure_minimal (s := G.region τ) (t := {z | G.ρ z ≤ 1-τ}) (fun y h => (show G.ρ y < 1-τ from h).le)
    (isClosed_le G.cont continuous_const) h

theorem nested (p : 0 < τ) : closure (G.region τ) ⊆ G.region 0 := by
  intro z hz
  change G.ρ z < 1-0
  linarith [G.closed hz]

theorem normalize (h : x ∈ frontier (G.region τ)) (p : τ < 1) :
    ∃ w : ℂ, G.ρ w = 1 ∧ x = ((1-τ:ℝ):ℂ)*w := by
  rw [(G.opened τ).frontier_eq] at h
  have e : G.ρ x = 1-τ := le_antisymm (G.closed h.1) (le_of_not_gt h.2)
  have l := sub_pos.mpr p
  refine ⟨((1-τ:ℝ)⁻¹:ℝ)*x,?_,?_⟩
  · rw [G.scale _ (inv_nonneg.mpr l.le),e,inv_mul_cancel₀ l.ne']
  rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ l.ne',Complex.ofReal_one,one_mul]

theorem extrapolate (p : 0 < τ) (q : τ < 1)
    (t : 2*τ*((k:ℝ)+1)^2 ≤ 1)
    (s : 2*τ*G.R*((k:ℝ)+1)^3*G.P < δ-τ)
    (h : x ∈ frontier (G.region τ)) :
    ∃ v : ℂ, v ≠ 0 ∧
      (∀ z, G.ρ z ≤ 1-δ → ‖v‖*((k:ℝ)+1)^3 < ‖x-z‖) ∧
      ∀ j ∈ Finset.Icc 1 (k+1), 1+τ ≤ G.ρ (sample x v j) ∧ G.ρ (sample x v j) ≤ 2 := by
  obtain ⟨w,b,rfl⟩ := G.normalize h q
  have nz : w ≠ 0 := by intro e;rw [e,G.zero] at b;norm_num at b
  refine ⟨((2*τ:ℝ):ℂ)*w,mul_ne_zero (by exact_mod_cast (by positivity : 2*τ ≠ 0)) nz,?_,?_⟩
  · intro z hz
    have c := G.lip (((1-τ:ℝ):ℂ)*w) z
    rw [G.scale _ (by linarith),b,mul_one,abs_le] at c
    have m := G.bound w
    rw [b,mul_one] at m
    rw [norm_mul,Complex.norm_of_nonneg (by positivity)]
    apply lt_of_mul_lt_mul_right _ G.pp.le
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left m (show 0 ≤ 2*τ by positivity))
      (show 0 ≤ ((k:ℝ)+1)^3 by positivity)) G.pp.le
    linarith [c.2]
  intro j hj
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
  have jl : (1:ℝ) ≤ j := by exact_mod_cast l
  have jr : (j:ℝ) ≤ k+1 := by exact_mod_cast r
  have a := mul_le_mul_of_nonneg_left (one_le_pow₀ jl (n := 2)) (by positivity : 0 ≤ 2*τ)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) jr 2) (by positivity : 0 ≤ 2*τ)
  have eq : sample (((1-τ:ℝ):ℂ)*w) (((2*τ:ℝ):ℂ)*w) j =
      ((1-τ+2*τ*j^2:ℝ):ℂ)*w := by unfold sample;push_cast;ring
  rw [eq,G.scale _ (by linarith),b,mul_one]
  constructor <;> linarith

#print axioms extrapolate
end
end Passive.Toeplitz.Gauge
