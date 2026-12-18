import Passive.Intrinsic

/-! The operator term can be computed on pairs of normal lines alone. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r Δ R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}

/-- Infimum of bounds is always attained. No compactness of the state set. -/
def leakage (C : Θ → Camera d n) (N : Ratios a b → Space n) :=
  sInf {z | Visible C N z ∧ 0 ≤ z}

theorem leakage_exact (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ) :
    Exact C (norms θ) (leakage C (norms θ)) ∧ 0 ≤ leakage C (norms θ) := by
  let S := {z | Visible C (norms θ) z ∧ 0 ≤ z}
  have ne : S.Nonempty := by
    refine ⟨L,?_,(reg θ).pos.le⟩
    intro μ t x _
    apply (abs_real_inner_le_norm _ _).trans
    rw [(reg θ).unit,one_mul]
    exact (reg μ).gain t x
  have nonneg : 0 ≤ leakage C (norms θ) := le_csInf ne (fun _ h => h.2)
  refine ⟨⟨?_,?_⟩,nonneg⟩
  · intro μ t x hx
    by_cases hz : x = 0
    · simp [hz]
    rw [← div_le_iff₀ (norm_pos_iff.mpr hz)]
    apply le_csInf ne
    intro c h
    rw [div_le_iff₀ (norm_pos_iff.mpr hz)]
    exact h.1 μ t x hx
  · intro c h
    let t : Ratios a b := ⟨a,le_rfl,(reg θ).interval.le⟩
    have e := h θ t (source o) (source_valid o).1
    rw [source_norm,mul_one] at e
    exact csInf_le (show BddBelow S from ⟨0,fun _ p => p.2⟩)
      ⟨h,(abs_nonneg _).trans e⟩

def offLine (u v : Space n) : Space n := u - (inner ℝ v u) • v

theorem off_normal (u v : Space n) (hv : ‖v‖ = 1) :
    inner ℝ v (offLine u v) = 0 := by
  rw [offLine,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  ring

theorem off_eq (u v y : Space n) (hy : inner ℝ v y = 0) :
    inner ℝ (offLine u v) y = inner ℝ u y := by
  rw [offLine,inner_sub_left,real_inner_smul_left,hy,mul_zero,sub_zero]

theorem angle_sq (u v : Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖offLine u v‖^2 = 1-(inner ℝ v u)^2 := by
  rw [← real_inner_self_eq_norm_sq,off_eq _ v _ (off_normal u v hv)]
  rw [offLine,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,
    real_inner_comm u v]
  ring

def angleSet (N : Θ → Ratios a b → Space n) (θ : Θ) :=
  {z | ∃ μ t, z = ‖offLine (N θ t) (N μ t)‖}

def spread (N : Θ → Ratios a b → Space n) (θ : Θ) := sSup (angleSet N θ)

theorem angle_le (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ μ : Θ) (t : Ratios a b) :
    ‖offLine (norms θ t) (norms μ t)‖ ≤ spread norms θ := by
  have bd : BddAbove (angleSet norms θ) := by
    refine ⟨1,?_⟩
    rintro _ ⟨ν,s,rfl⟩
    nlinarith [angle_sq _ _ ((reg θ).unit s) ((reg ν).unit s),sq_nonneg (inner ℝ (norms ν s) (norms θ s))]
  exact le_csSup bd ⟨μ,t,rfl⟩

theorem via_angles (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ) :
    leakage C (norms θ) ≤ spread norms θ*L := by
  apply (leakage_exact reg θ).1.2
  intro μ t x _
  have e := off_eq (norms θ t) (norms μ t) _ ((reg μ).normal t x)
  rw [← e,mul_assoc]
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul (angle_le reg θ μ t) ((reg μ).gain t x) (norm_nonneg _)
    ((norm_nonneg _).trans (angle_le reg θ μ t))

theorem angle_lower (reg : ∀ μ, Regular o (C μ) (norms μ) τ L) (θ : Θ) :
    spread norms θ ≤ 2*L*leakage C (norms θ) := by
  let s : Ratios a b := ⟨a,le_rfl,(reg θ).interval.le⟩
  apply csSup_le (show (angleSet norms θ).Nonempty from ⟨_,θ,s,rfl⟩)
  rintro _ ⟨μ,t,rfl⟩
  obtain ⟨B,hB,solve⟩ := (reg μ).inverse t
  obtain ⟨⟨vis,_⟩,hp⟩ := leakage_exact reg θ
  let D := leakage C (norms θ)
  let z := offLine (norms θ t) (norms μ t)
  have hz := off_normal (norms θ t) (norms μ t) ((reg μ).unit t)
  let w := B z
  let f := (innerₗ (Space n) (norms θ t)).comp ((C μ).op t)
  have eq : f w = ‖z‖^2 := by
    change inner ℝ (norms θ t) ((C μ).op t (B z)) = _
    rw [solve _ hz,← off_eq _ (norms μ t) z hz,real_inner_self_eq_norm_sq]
  have bound (x : Space d) : |f (plus x)| ≤ D*‖x‖ :=
    (vis μ t _ (fun i => le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (parts.small _) hp)
  have a := bound w
  have b' := bound (-w)
  rw [norm_neg] at b'
  have e : ‖z‖^2 ≤ 2*D*‖w‖ := by
    have g := abs_sub (f (plus w)) (f (plus (-w)))
    rw [← map_sub,parts.diff,eq,abs_of_nonneg (sq_nonneg _)] at g
    linarith
  have h : 0 ≤ D := hp
  have hl := (reg θ).pos
  change ‖z‖ ≤ 2*L*D
  by_cases zero : z = 0
  · rw [zero,norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  have m : ‖w‖ ≤ L*‖z‖ := hB z
  linarith [mul_le_mul_of_nonneg_left m h]

#print axioms leakage_exact
#print axioms angle_sq
#print axioms via_angles
#print axioms angle_lower
end
end Passive.Sensor
