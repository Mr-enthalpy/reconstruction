import Passive.IntegralRisk

/-! A calibration fiber consisting of a shared pencil with an uncertain gain.
The noiseless criterion uses every available pixel, with no restriction on the decoder. -/
namespace Passive.Aperture
noncomputable section
open Finset
open Core Sensor Kernel
variable {Θ : Type} {d n : ℕ} {a b r τ L : ℝ} {o : Fin d}
  {N : Ratios 0 (1/4) → Space n} {K : Camera d n}
  {C : Θ → Camera d n} {g : Θ → ℝ}


theorem separates (reg : Regular o K N τ L) {t s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/4))
    {x w : Space d} (hx : Valid o x) (eq : K.op t x = K.op s w) : t = s := by
  let u : Ratios 0 (1/4) := ⟨s,hs⟩
  have step := shift K s (t-s) x
  rw [add_sub_cancel,eq] at step
  have z := congrArg (fun y => inner ℝ (N u) y) step
  dsimp only at z
  rw [inner_add_right,real_inner_smul_right,
    show inner ℝ (N u) (K.op s x) = 0 from reg.normal u x,
    show inner ℝ (N u) (K.op s w) = 0 from reg.normal u w,zero_add] at z
  have nz := abs_pos.mp (reg.scale.trans_le (reg.transverse u x hx))
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right nz)

theorem gain_exact (reg : Regular o K N τ L)
    (same : ∀ θ t, (C θ).op t = K.op (g θ*t))
    (gains : ∀ θ, 0 < g θ ∧ g θ ≤ 1)
    (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1/4) :
    Can (Obs o C a b 0) r ↔ PairTest (fun z => ∃ θ, z = g θ) a b 0 (2*r) := by
  have pos : ∀ z, (∃ θ, z = g θ) → 0 < z := by rintro _ ⟨θ,rfl⟩;exact (gains θ).1
  rw [← test_iff pos lo ab le_rfl]
  constructor
  · intro ach
    rintro _ _ t s ⟨θ,rfl⟩ ⟨ν,rfl⟩ ht hs close
    have e : g θ*t = g ν*s := by linarith [close.1,close.2]
    have f := exact_obs (C := C) (o := o) (a := a) (b := b) (ε := 0)
      le_rfl ht (source_valid o) θ
    have h := exact_obs (C := C) (o := o) (a := a) (b := b) (ε := 0)
      le_rfl hs (source_valid o) ν
    rw [same,e] at f
    rw [same] at h
    exact necessary ach _ _ _ f h
  · intro test
    apply sufficient RealWindow.complete_real
    rintro y t s ⟨ht,θ,x,hx,p⟩ ⟨hs,ν,w,_,q⟩
    have eq := (sub_eq_zero.mp (norm_le_zero_iff.mp p)).symm.trans
      (sub_eq_zero.mp (norm_le_zero_iff.mp q))
    rw [same,same] at eq
    have sp := lo.trans hs.1
    have h : g ν*s ∈ Set.Icc (0:ℝ) (1/4) :=
      ⟨mul_nonneg (gains ν).1.le sp,(mul_le_of_le_one_left sp (gains ν).2).trans
        (hs.2.trans hi)⟩
    have e := separates reg h hx eq
    apply test _ _ _ _ ⟨θ,rfl⟩ ⟨ν,rfl⟩ ht hs
    exact ⟨by linarith,by linarith⟩

theorem equal_columns {M P : Space d →ₗ[ℝ] Space n}
    (eq : ∀ j, M (source j) = P (source j)) : M = P := by
  apply LinearMap.ext
  intro x
  have expand : (∑ j : Fin d, x j • source j) = x := by
    apply (coords d).injective
    rw [map_sum]
    ext i
    simp [sum_apply,coords,source,Pi.single_apply]
  rw [← expand,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,map_smul,eq]

#print axioms gain_exact
end
end Passive.Aperture
