import Passive.Mask
import Mathlib.Topology.Instances.Matrix

namespace Passive.MomentSplit
noncomputable section
open Matrix Filter
open scoped Topology
variable {R J I : Type} [Fintype R] [DecidableEq R] [Fintype J] [Fintype I]


theorem small_solve (A : ℝ → Matrix R J ℝ) (B : Matrix J R ℝ)
    (b : ℝ → R → ℝ) (ca : Continuous A) (cb : Continuous b)
    (unit : A 0 * B = 1) (z : b 0 = 0) (δ : J → ℝ) (p : ∀ j, 0 < δ j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ d : J → ℝ, A t *ᵥ d = b t ∧ ∀ j, |d j| < δ j := by
  let C := fun t => A t * B
  let u := fun t => B *ᵥ ((C t).adjugate *ᵥ b t)
  have cc : Continuous C := ca.matrix_mul continuous_const
  have cu : Continuous u :=
    continuous_const.matrix_mulVec (cc.matrix_adjugate.matrix_mulVec cb)
  have dn : (C 0).det ≠ 0 := by simp [C,unit]
  have sm : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, |(C t).det⁻¹ * u t j| < δ j := by
    apply eventually_all.mpr
    intro j
    have f : ContinuousAt (fun t => |(C t).det⁻¹ * u t j|) 0 :=
      ((cc.matrix_det.continuousAt.inv₀ dn).mul
        ((continuous_apply j).comp cu).continuousAt).abs
    exact f.tendsto.eventually_lt_const (by simpa [u,z] using p j)
  filter_upwards [sm,cc.matrix_det.continuousAt.eventually_ne dn] with t h g
  refine ⟨(C t).det⁻¹ • u t,?_,h⟩
  unfold u
  rw [mulVec_smul,mulVec_mulVec,mulVec_mulVec]
  change (C t).det⁻¹ • ((C t * (C t).adjugate) *ᵥ b t) = _
  rw [mul_adjugate,smul_mulVec,one_mulVec,inv_smul_smul₀ g]

def secants (A : Matrix R J ℝ) (D : R → I → ℝ → ℝ) (t : ℝ) :
    Matrix R (J ⊕ I) ℝ :=
  Matrix.of fun r => Sum.elim (A r) (fun i => (D r i t + D r i (-t))/2)

def forcing (D : R → I → ℝ → ℝ) (w : I → ℝ) (Y : R → ℝ) (t : ℝ) (r : R) :=
  -(t*Y r + ∑ i, w i/4 * (D r i t-D r i (-t)))

/-- The same two positive weights must repair every observed entry. -/
theorem split_solve (A : Matrix R J ℝ) (F D : R → I → ℝ → ℝ)
    (cd : ∀ r i, Continuous (D r i)) (form : ∀ r i t, F r i t = F r i 0 + t*D r i t)
    (B : Matrix (J ⊕ I) R ℝ) (right : secants A D 0 * B = 1)
    (Y : R → ℝ) (w : I → ℝ) (p : ∀ i, 0 < w i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (d : J → ℝ) (a b : I → ℝ),
      (∀ j, |d j| < 1) ∧ (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = w i/2) ∧
      ∀ r, t^2*Y r + (∑ j, t*d j*A r j) +
        (∑ i, (a i*F r i t + b i*F r i (-t))) = ∑ i, w i/2 * F r i 0 := by
  have ca : Continuous (secants A D) := by
    apply continuous_matrix
    intro r j
    cases j with
    | inl j => exact continuous_const
    | inr i => exact ((cd r i).add ((cd r i).comp continuous_neg)).div_const 2
  have cb : Continuous (forcing D w Y) := by
    apply continuous_pi
    intro r
    exact ((continuous_id.mul continuous_const).add (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((cd r i).sub ((cd r i).comp continuous_neg)))).neg
  let δ : J ⊕ I → ℝ := Sum.elim (fun _ => 1) (fun i => w i/2)
  have pos : ∀ j, 0 < δ j := by
    rintro (j|i)
    · exact zero_lt_one
    · exact half_pos (p i)
  have z : forcing D w Y 0 = 0 := by ext; simp [forcing]
  filter_upwards [small_solve _ _ _ ca cb right z δ pos] with t ht
  obtain ⟨d,eq,size⟩ := ht
  refine ⟨fun j => d (.inl j),fun i => w i/4 + d (.inr i)/2,
    fun i => w i/4 - d (.inr i)/2,fun j => size (.inl j),?_,?_⟩
  · intro i
    have q : |d (.inr i)| < w i/2 := size _
    obtain ⟨u,v⟩ := abs_lt.mp q
    exact ⟨by linarith,by linarith,by ring⟩
  intro r
  have f := congrFun eq r
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,secants,of_apply,
    Sum.elim_inl,Sum.elim_inr,forcing] at f
  have k : ∑ j, t*d (.inl j)*A r j = t*∑ j, A r j*d (.inl j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have l : ∑ i, ((w i/4+d (.inr i)/2)*F r i t+(w i/4-d (.inr i)/2)*F r i (-t)) =
      (∑ i, w i/2 * F r i 0) + t*((∑ i, w i/4*(D r i t-D r i (-t))) +
        ∑ i, (D r i t+D r i (-t))/2 * d (.inr i)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [form r i t,form r i (-t)]
    ring
  rw [k,l]
  linarith only [congrArg (fun c => t*c) f]

#print axioms small_solve
#print axioms split_solve
end
end Passive.MomentSplit
