import Passive.Toeplitz.ToeplitzGaugeIdent

namespace Passive.Toeplitz
noncomputable section
open Real

namespace Gauge

structure Perturbation {ι : Type*} [Fintype ι] (s : ι → ℂ) where
  q : ℂ → ℝ
  L : ℝ
  L_nonneg : 0 ≤ L
  nonneg : ∀ z, 0 ≤ q z
  lip : ∀ u v, |q u-q v| ≤ L*‖u-v‖
  scale : ∀ (t : ℝ), 0 ≤ t → ∀ z, q ((t:ℂ)*z) = t*q z
  vanish : ∀ i, q (s i) = 0
  witness : ∃ z, 0 < q z

def realAxisPerturbation {n : ℕ} (s : Fin n → ℝ) :
    Perturbation (fun i => (s i : ℂ)) where
  q := fun z => |z.im|
  L := 1
  L_nonneg := by norm_num
  nonneg := fun z => abs_nonneg _
  lip := by
    intro u v
    have h := abs_norm_sub_norm_le u.im v.im
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hi : ‖u.im-v.im‖ ≤ ‖u-v‖ := by
      simpa [Real.norm_eq_abs, Complex.sub_im] using Complex.abs_im_le_norm (u-v)
    exact h.trans (by simpa using hi)
  scale := by
    intro t ht z
    simp [Complex.mul_im, abs_mul, abs_of_nonneg ht]
  vanish := by
    intro i
    simp
  witness := ⟨Complex.I, by simp⟩

def Obs {ι : Type*} [Fintype ι] (s : ι → ℂ) (G : Gauge) : ι → ℝ :=
  fun i => G.ρ (s i)

def perturb {ι : Type*} [Fintype ι] {s : ι → ℂ} (G : Gauge)
    (Q : Perturbation s) (ε : ℝ) (εp : 0 ≤ ε) : Gauge where
  ρ := fun z => G.ρ z + ε*Q.q z
  P := G.P + ε*Q.L
  R := G.R
  pp := add_pos_of_pos_of_nonneg G.pp (mul_nonneg εp Q.L_nonneg)
  rp := G.rp
  lip := by
    intro u v
    have hg := G.lip u v
    have hq := Q.lip u v
    calc
      |(G.ρ u + ε*Q.q u) - (G.ρ v + ε*Q.q v)| =
          |(G.ρ u-G.ρ v) + ε*(Q.q u-Q.q v)| := by ring_nf
      _ ≤ |G.ρ u-G.ρ v| + |ε*(Q.q u-Q.q v)| := abs_add_le _ _
      _ ≤ G.P*‖u-v‖ + ε*(Q.L*‖u-v‖) := by
        rw [abs_mul, abs_of_nonneg εp]
        exact add_le_add hg
          (mul_le_mul_of_nonneg_left hq εp)
      _ = (G.P+ε*Q.L)*‖u-v‖ := by ring
  bound := by
    intro z
    exact (G.bound z).trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg εp (Q.nonneg z))) G.rp.le))
  scale := by
    intro t ht z
    rw [G.scale t ht, Q.scale t ht]
    ring

theorem perturb_obs {ι : Type*} [Fintype ι] {s : ι → ℂ} (G : Gauge)
    (Q : Perturbation s) (ε : ℝ) (εp : 0 ≤ ε) :
    Obs s (perturb G Q ε εp) = Obs s G := by
  funext i
  simp [Obs, perturb, Q.vanish]

theorem perturb_distinct {ι : Type*} [Fintype ι] {s : ι → ℂ} (G : Gauge)
    (Q : Perturbation s) (ε : ℝ) (εp : 0 < ε) :
    (perturb G Q ε εp.le).ρ ≠ G.ρ := by
  obtain ⟨z,hz⟩ := Q.witness
  intro h
  have e := congrFun h z
  simp only [perturb] at e
  nlinarith

theorem no_finite_reconstructor {ι : Type*} [Fintype ι] {s : ι → ℂ}
    {G H : Gauge} (same : Obs s G = Obs s H) (different : G.ρ ≠ H.ρ) :
    ¬ ∃ rec : (ι → ℝ) → (ℂ → ℝ),
      rec (Obs s G) = G.ρ ∧ rec (Obs s H) = H.ρ := by
  rintro ⟨rec,hg,hh⟩
  apply different
  rw [← hg, ← hh, same]

theorem finite_observation_collision {ι : Type*} [Fintype ι] {s : ι → ℂ}
    (G : Gauge) (Q : Perturbation s) (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge, Obs s H = Obs s G ∧ H.ρ ≠ G.ρ := by
  refine ⟨perturb G Q ε εp.le, perturb_obs G Q ε εp.le, ?_⟩
  exact perturb_distinct G Q ε εp

theorem real_axis_collision {n : ℕ} (G : Gauge) (s : Fin n → ℝ)
    (ε : ℝ) (εp : 0 < ε) :
    ∃ H : Gauge,
      Obs (fun i => (s i : ℂ)) H =
        Obs (fun i => (s i : ℂ)) G ∧ H.ρ ≠ G.ρ := by
  exact finite_observation_collision G (realAxisPerturbation s) ε εp

end Gauge
end
end Passive.Toeplitz
