import Passive.Augment

/-! Calibration error measured after applying the nominal left normal.
The full operator discrepancy only has to fit a local neighborhood. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r e Δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ} {N : Ratios a b → Space n}
  {A : V k →ₗ[ℝ] Space n}

/-- Least uniform bound on all nonnegative input directions. -/
def Visible (C : Θ → Camera d n) (N : Ratios a b → Space n) (Δ : ℝ) :=
  ∀ μ t (x : Space d), (∀ i, 0 ≤ x i) →
    |inner ℝ (N t) ((C μ).op t x)| ≤ Δ*‖x‖

def Exact (C : Θ → Camera d n) (N : Ratios a b → Space n) (Δ : ℝ) :=
  Visible C N Δ ∧ ∀ c, Visible C N c → Δ ≤ c

/-- Orientation of N is fixed per ratio, across the entire calibration set. -/
def Facing (o : Fin d) (C : Θ → Camera d n) (N : Ratios a b → Space n) (τ : ℝ) :=
  ∀ μ t x, Valid o x → τ ≤ inner ℝ (N t) ((C μ).slope x)

theorem project_bound (norms : Θ → Ratios a b → Space n)
    (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (vis : Visible C N Δ) (hΔ : 0 ≤ Δ) {y : Space n}
    {s : ℝ} (p : Obs o C a b ε y s) (t : Ratios a b) (hn : ‖N t‖ = 1) :
    ‖y‖ ≤ ε + 2*L ∧ ∃ μ x, Valid o x ∧
      |inner ℝ (N t) y - (s-t.val)*inner ℝ (N t) ((C μ).slope x)| ≤ ε + 2*Δ := by
  obtain ⟨hs,μ,x,hx,g⟩ := p
  have h := (reg μ).gain ⟨s,hs⟩ x
  have bnd : ‖y‖ ≤ ε+2*L :=
    (norm_le_norm_sub_add y ((C μ).op s x)).trans (add_le_add g
      (by rw [mul_comm]; exact h.trans (mul_le_mul_of_nonneg_left hx.2.2 (reg μ).pos.le)))
  refine ⟨bnd,μ,x,hx,?_⟩
  have bound := (abs_real_inner_le_norm (N t) (y-(C μ).op s x))
  rw [hn,one_mul,inner_sub_right] at bound
  have err := bound.trans g
  have q := (vis μ t x hx.1).trans (mul_le_mul_of_nonneg_left hx.2.2 hΔ)
  have eq := shift (C μ) t (s-t.val) x
  rw [add_sub_cancel] at eq
  rw [eq,inner_add_right,real_inner_smul_right] at err
  obtain ⟨l,u⟩ := abs_le.mp err
  obtain ⟨l',u'⟩ := abs_le.mp q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem visible_upper {norms : Θ → Ratios a b → Space n}
    (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (vis : Visible C (norms θ) Δ) (face : Facing o C (norms θ) τ)
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) (he : 0 ≤ e)
    (good : ∀ t, ∃ v, ‖norms θ t-A v‖ ≤ e) :
    Can (Read (read A) (Obs o C a b ε)) (4*L*(e+ε+Δ)/τ) := by
  rw [compressed_iff RealWindow.complete_real]
  intro y z t s p q same
  have hL := (reg θ).pos.le
  let u : Ratios a b := ⟨s,q.1⟩
  let m := norms θ u
  have hm : ‖m‖ = 1 := (reg θ).unit u
  obtain ⟨a1,μ,x,hx,b1⟩ := project_bound norms reg vis hΔ p u hm
  obtain ⟨a2,ν,w,_,b2⟩ := project_bound norms reg vis hΔ q u hm
  have hz : read A (y-z) = 0 := by rw [map_sub,same,sub_self]
  have hidden : |inner ℝ m (y-z)| ≤ min e 1 * ‖y-z‖ := by
    rcases le_total e 1 with h|h
    · rw [min_eq_left h]; exact (residual A _ he).mp (good u) _ hz
    · rw [min_eq_right h]; simpa only [hm] using abs_real_inner_le_norm m (y-z)
  have h1 := mul_le_mul_of_nonneg_left
    ((norm_sub_le y z).trans (add_le_add a1 a2)) (le_min he zero_le_one)
  have upper : |inner ℝ m y-inner ℝ m z| ≤ 2*ε + 4*L*e := by
    rw [← inner_sub_right]
    apply hidden.trans
    linarith [mul_le_mul_of_nonneg_left (min_le_left e 1) hL,
      mul_le_mul_of_nonneg_left (min_le_right e 1) hε]
  let B := inner ℝ m ((C μ).slope x)
  change |inner ℝ m y-(t-s)*B| ≤ _ at b1
  change |inner ℝ m z-(s-s)*_| ≤ _ at b2
  rw [sub_self,zero_mul,sub_zero] at b2
  have main : |(t-s)*B| ≤ 4*ε+4*L*e+4*Δ := by
    obtain ⟨c1,c2⟩ := abs_le.mp b1
    obtain ⟨d1,d2⟩ := abs_le.mp b2
    obtain ⟨f1,f2⟩ := abs_le.mp upper
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul] at main
  have r := (mul_le_mul_of_nonneg_left
    ((face μ u x hx).trans (le_abs_self B)) (abs_nonneg (t-s))).trans main
  have bnd : |t-s| ≤ 2*(4*L*(e+ε+Δ)/τ) := by
    rw [← mul_div_assoc,le_div_iff₀ (reg θ).scale]
    linarith [mul_le_mul_of_nonneg_right (reg θ).large hε,
      mul_le_mul_of_nonneg_right (reg θ).large hΔ,mul_nonneg hL he]
  exact ⟨(abs_le.mp bnd).2,by linarith [(abs_le.mp bnd).1]⟩

#print axioms visible_upper
end
end Passive.Sensor
