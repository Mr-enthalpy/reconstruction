import Passive.Toeplitz.ToeplitzPair
import Passive.Toeplitz.ToeplitzWindow

namespace Passive.Toeplitz
noncomputable section
open Real Arc
open scoped ComplexConjugate

theorem dyadic_exists (L : ℝ) : ∃ m : ℕ, 64*L^2 ≤ (2:ℝ)^m ∧ (2:ℝ)^m ≤ 2*(1+64*L^2) := by
  obtain ⟨m,h,l⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 1+64*L^2 by nlinarith)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨m+1,by linarith,by rw [pow_succ];linarith⟩

namespace Pair
variable (S : Pair) {τ : ℝ} {z : ℂ}

def L (τ : ℝ) := phaseRate S.B S.A (S.gap τ)
def level (τ : ℝ) := (dyadic_exists (S.L τ)).choose
def order (τ : ℝ) : ℕ := ⌈24*(S.B*(S.level τ+1))^2+1⌉₊

def budget (h : 0 < τ) : Budget where
  α := S.gap τ
  B := S.B
  L := S.L τ
  A := S.A
  M := S.M
  m := S.level τ
  n := S.order τ
  pos := S.gap_pos h
  an := S.ap.le
  mn := S.mp.le
  dyadic := (dyadic_exists _).choose_spec.1
  order := Nat.le_ceil _

theorem uniform (h : S.G.ρ z ≤ 2) :
    Slope (mix S.f S.g z) S.M ∧ ∀ w, ‖w‖ = 1 → ‖mix S.f S.g z w‖ ≤ S.M := by
  have b := (S.G.bound z).trans (mul_le_mul_of_nonneg_left h S.G.rp.le)
  have j : ‖z‖*S.Q ≤ 2*S.G.R*S.Q := mul_le_mul_of_nonneg_right (by linarith) S.qp.le
  constructor
  · intro u v hu hv
    rw [mix,mix,show S.f u-z*S.g u-(S.f v-z*S.g v) =
      S.f u-S.f v-z*(S.g u-S.g v) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,M,add_mul]
    apply add_le_add (S.sf u v hu hv)
    apply (mul_le_mul_of_nonneg_left (S.sg u v hu hv) (norm_nonneg z)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right j (norm_nonneg _)
  intro w hw
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (S.mf w hw) ((mul_le_mul_of_nonneg_left (S.mg w hw) (norm_nonneg z)).trans j)

theorem inside (p : 0 < τ) (h : S.G.ρ z ≤ 1-τ) :
    (S.budget p).fits (down (mix S.f S.g z)) := by
  obtain ⟨s,b⟩ := S.uniform (z := z) (by linarith)
  have l : Slope (down (mix S.f S.g z)) S.A := by
    intro u v hu hv
    let a := mix S.f S.g z
    change ‖conj u*a u-conj v*a v‖ ≤ _
    rw [show conj u*a u-conj v*a v = conj u*(a u-a v)+(conj u-conj v)*a v by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_conj,hu,one_mul,norm_mul,← map_sub,Complex.norm_conj,
      mul_comm ‖u-v‖,A,two_mul,add_mul]
    exact add_le_add (s u v hu hv) (mul_le_mul_of_nonneg_right (b v hv) (norm_nonneg _))
  refine ⟨(S.inner_angle (z := z) (by linarith)).symbol S.bp' S.ap.le (S.gap_pos p) ?_ l,
    l,fun w hw => ?_⟩
  · intro w hw
    rw [down,norm_mul,Complex.norm_conj,hw,one_mul]
    exact S.sep (by rw [abs_of_nonneg (by linarith : 0 ≤ 1-S.G.ρ z)];linarith) hw
  rw [down,norm_mul,Complex.norm_conj,hw,one_mul]
  exact b w hw

theorem outside (p : 0 < τ) (h : 1+τ ≤ S.G.ρ z) (r : S.G.ρ z ≤ 2) :
    (S.budget p).fits (mix S.f S.g z) := by
  obtain ⟨s,b⟩ := S.uniform r
  have j : Slope (mix S.f S.g z) S.A := fun u v hu hv => (s _ _ hu hv).trans
    (mul_le_mul_of_nonneg_right (by unfold A;linarith [S.mp]) (norm_nonneg _))
  refine ⟨(S.outer_angle (z := z) (by linarith)).symbol S.bp' S.ap.le (S.gap_pos p) ?_ j,j,b⟩
  intro w hw
  exact S.sep (by rw [abs_of_nonpos (by linarith : 1-S.G.ρ z ≤ 0)];linarith) hw

#print axioms inside
#print axioms outside
end Pair
end
end Passive.Toeplitz
