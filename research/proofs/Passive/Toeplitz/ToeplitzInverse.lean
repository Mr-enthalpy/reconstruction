import Passive.Toeplitz.ToeplitzEnds
import Passive.Toeplitz.ToeplitzClip

namespace Passive.Toeplitz
noncomputable section
open Real Arc
variable {d N m n : ℕ} {a : ℂ → ℂ} {A M D B L α : ℝ}

def cost (N : ℕ) (A M D : ℝ) := (1+D*M)*N+D*A

theorem splice (T : Ray.Space d →ₗ[ℂ] Ray.Space d)
    (up : ∀ x, ‖T x‖ ≤ M*‖x‖) (dn : 0 ≤ D) (mn : 0 ≤ M)
    {x v y : Ray.Space d} {r : ℝ}
    (lo : ‖y‖ ≤ D*‖T y‖) (err : ‖v-y‖ ≤ N*r*‖x‖)
    (main : ‖T v‖ ≤ 2*‖T x‖+A*r*‖x‖) :
    ‖v‖ ≤ 2*D*‖T x‖+cost N A M D*r*‖x‖ := by
  have e := up (v-y)
  rw [map_sub,norm_sub_rev] at e
  have j := (norm_le_norm_sub_add (T y) (T v)).trans
    (add_le_add (e.trans (mul_le_mul_of_nonneg_left err mn)) main)
  apply (norm_le_norm_sub_add v y).trans
  apply (add_le_add err (lo.trans (mul_le_mul_of_nonneg_left j dn))).trans
  unfold cost
  exact le_of_eq (by ring)

def Inverse (T : Ray.Space d →ₗ[ℂ] Ray.Space d) (D : ℝ) :=
  ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ D*‖y‖

theorem inverse_of_lower (T : Ray.Space d →ₗ[ℂ] Ray.Space d)
    (h : ∀ x, ‖x‖ ≤ D*‖T x‖) : Inverse T D := by
  have i : Function.Injective T := by
    intro x y e
    have r := h (x-y)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at r
    exact sub_eq_zero.mp (norm_le_zero_iff.mp r)
  intro y
  obtain ⟨x,rfl⟩ := LinearMap.surjective_of_injective i y
  exact ⟨x,rfl,h _⟩

theorem join_ends (p : Regular a) (s : Slope a A)
    (u : ∀ z, ‖z‖ = 1 → ‖a z‖ ≤ M) (an : 0 ≤ A) (dn : 0 ≤ D)
    (pd : π ≤ (d:ℝ)) (big : 4*π*cost N A M D ≤ d)
    (ends : ∀ x : Ray.Space d, ((∀ i : Fin d, d-N ≤ i.val → x i = 0) ∨
      (∀ i : Fin d, i.val < N → x i = 0)) → ‖x‖ ≤ D*‖op p d d x‖) :
    ∀ x, ‖x‖ ≤ 4*D*‖op p d d x‖ := by
  intro x
  let T := op p d d
  have mn := (norm_nonneg _).trans (u _ norm_one)
  have cn : 0 ≤ cost N A M D := by unfold cost;positivity
  obtain ⟨t,h,l⟩ := half_turn pd
  have small : cost N A M D*‖unitCircle t-1‖ ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left l cn).trans
    rw [← mul_div_assoc,div_le_iff₀ (pi_pos.trans_le pd)]
    linarith
  have v := (norm_le_norm_sub_add (T (spin t x)) (spin t (T x))).trans
    (add_le_add (commute p s t x d) (spin_norm t (T x)).le)
  change ‖T (spin t x)‖ ≤ A*‖unitCircle t-1‖*‖x‖+‖T x‖ at v
  obtain ⟨y,cy,ey⟩ := cut_left x h N
  obtain ⟨z,cz,ez⟩ := cut_right x t N
  have up : ∀ x, ‖T x‖ ≤ M*‖x‖ := fun w => upper p u w d
  have b := splice T up dn mn (ends y (.inl cy)) ey (A := A)
    (by rw [map_add];linarith [norm_add_le (T x) (T (spin t x))])
  have c := splice T up dn mn (ends z (.inr cz)) ez (A := A)
    (by rw [map_sub];linarith [norm_sub_le (T x) (T (spin t x))])
  have i := norm_add_le (x+spin t x) (x-spin t x)
  rw [show x+spin t x+(x-spin t x) = (2:ℂ) • x by rw [two_smul];abel,
    norm_smul,Complex.norm_ofNat] at i
  change ‖x‖ ≤ 4*D*‖T x‖
  linarith [mul_le_mul_of_nonneg_right small (norm_nonneg x)]

theorem Symbol.inverse (sym : Symbol a α B L) (p : Regular a) (s : Slope a A)
    (u : ∀ z, ‖z‖ = 1 → ‖a z‖ ≤ M) (an : 0 ≤ A) (pos : 0 < α)
    (l : 64*L^2 ≤ (2:ℝ)^m) (h : 24*(B*(m+1))^2+1 ≤ (n:ℝ)) (r : n*2^m < d)
    (pd : π ≤ (d:ℝ)) (big : 4*π*cost (n*2^m) A M (loss α B m) ≤ d) :
    Inverse (op p d d) (4*loss α B m) :=
  inverse_of_lower _ (join_ends p s u an (loss_pos pos _ _).le pd big (sym.ends p pos l h r))

#print axioms Symbol.inverse
end
end Passive.Toeplitz
