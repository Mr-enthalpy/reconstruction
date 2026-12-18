import Passive.Split
import Passive.Window

/-! Compressing a pencil on a nonnegative cone. Use a direction in the
measurement kernel directly, without division by a small normal response. -/
namespace Passive.Kernel
noncomputable section
open Split Core
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

structure Pencil (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  base : X →ₗ[ℝ] Y
  slope : X →ₗ[ℝ] Y

def Pencil.op (K : Pencil X Y) (t : ℝ) := K.base + t • K.slope

theorem shift (K : Pencil X Y) (t h : ℝ) (x : X) :
    K.op (t+h) x = K.op t x + h • K.slope x := by
  simp only [Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,add_smul,add_assoc]

variable {K : Pencil X Y} {N : Y →ₗ[ℝ] ℝ} {B : Y →ₗ[ℝ] X}
  {P : X → X} {t M L σ : ℝ} {p : Y}

def correct (K : Pencil X Y) (B : Y →ₗ[ℝ] X) (N : Y →ₗ[ℝ] ℝ) (p : Y) (σ : ℝ) :
    X →ₗ[ℝ] X :=
  σ • B.comp (((N p) • K.slope) - (N.comp K.slope).smulRight p)

theorem formula (x : X) :
    correct K B N p σ x = σ • B ((N p) • K.slope x - N (K.slope x) • p) := rfl

theorem small (hb : Cap B M) (hn : Cap N 1) (hd : Cap K.slope L)
    (hm : 0 ≤ M) (hp : ‖p‖ ≤ 1) (hs : |σ| *M*(2*L) ≤ 1/2) :
    Cap (correct K B N p σ) (1/2) := by
  have u (y : Y) : ‖N y‖ ≤ ‖y‖ := by simpa using hn y
  intro x
  rw [formula,norm_smul]
  have a : ‖(N p) • K.slope x‖ ≤ L*‖x‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((u p).trans hp)).trans (hd _)
  have b : ‖N (K.slope x) • p‖ ≤ L*‖x‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans ((u _).trans (hd _))
  have e : ‖(N p) • K.slope x - N (K.slope x) • p‖ ≤ (2*L)*‖x‖ :=
    (norm_sub_le _ _).trans (by linarith)
  apply (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left e hm))
    (norm_nonneg σ)).trans
  rw [Real.norm_eq_abs,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem match_readout (Lout : Y →ₗ[ℝ] Z) (hidden : Lout p = 0)
    (solve : ∀ y, N y = 0 → K.op t (B y) = y)
    (x : X) :
    Lout (K.op t (x+correct K B N p σ x)) = Lout (K.op (t+σ*N p) x) := by
  have h : N ((N p) • K.slope x - N (K.slope x) • p) = 0 := by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  rw [formula,map_add (K.op t),map_smul,solve _ h,shift,mul_smul,smul_sub,
    map_add Lout,map_sub Lout,map_smul Lout σ (N (K.slope x) • p),map_smul Lout _ p,
    hidden,smul_zero,smul_zero,sub_zero,map_add Lout]

variable [CompleteSpace X]

theorem adjust (A : X →ₗ[ℝ] X) (ha : Cap A (1/2)) (pp : Parts P)
    {x : X} (hx : ‖x‖ ≤ 1) :
    ∃ w : X, ‖w‖ ≤ 1 ∧ x + P w = (x + P (-w)) + A (x + P (-w)) := by
  let f (w : X) := A (x + P (-w))
  have start : ‖f 0‖ ≤ 1/2 := by
    simp only [f,neg_zero,pp.zero,add_zero]
    linarith [ha x]
  have lip (v w : X) (_ : ‖v‖ ≤ 1) (_ : ‖w‖ ≤ 1) :
      ‖f v-f w‖ ≤ 1/2 * ‖v-w‖ := by
    unfold f
    rw [← map_sub,add_sub_add_left_eq_sub]
    apply (ha _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (pp.lip _ _).trans
    rw [neg_sub_neg,norm_sub_rev]
  obtain ⟨w,hw,h⟩ := on_ball f zero_le_one start lip
  refine ⟨w,hw,?_⟩
  unfold f at h
  rw [h,add_assoc,add_comm (P (-w)),← eq_add_of_sub_eq (pp.diff w)]

theorem collide (Lout : Y →ₗ[ℝ] Z) (hidden : Lout p = 0)
    (solve : ∀ y, N y = 0 → K.op t (B y) = y)
    (hb : Cap B M) (hn : Cap N 1) (hd : Cap K.slope L)
    (hm : 0 ≤ M) (hp : ‖p‖ ≤ 1) (hs : |σ| *M*(2*L) ≤ 1/2)
    (pp : Parts P) {x : X} (hx : ‖x‖ ≤ 1) :
    ∃ w : X, ‖w‖ ≤ 1 ∧
      Lout (K.op t (x+P w)) = Lout (K.op (t+σ*N p) (x+P (-w))) := by
  obtain ⟨w,hw,eq⟩ := adjust _ (small hb hn hd hm hp hs) pp hx
  exact ⟨w,hw,by rw [eq]; exact match_readout Lout hidden solve _⟩

#print axioms adjust
#print axioms collide
end
end Passive.Kernel
