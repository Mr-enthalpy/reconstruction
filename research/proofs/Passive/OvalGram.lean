import Passive.OvalBasis

namespace Passive.Oval
noncomputable section
open Arc Sensor Real Finset Principal Cosine
open scoped Matrix
variable {n d k : ℕ} {a b : ℝ}

def rays (n : ℕ) (η t : ℝ) : Space n :=
  WithLp.toLp 2 ((coefficients n η) *ᵥ (raw n 0 t))

def back (η : ℝ) (v : Space n) : Space n :=
  WithLp.toLp 2 ((fun j => v j) ᵥ* (coefficients n η))

theorem dot (η t : ℝ) (v : Space n) :
    inner ℝ (rays n η t) v = inner ℝ (raw n 0 t) (back η v) := by
  rw [raw_dot]
  have e : inner ℝ (rays n η t) v = (fun j => v j) ⬝ᵥ ((coefficients n η) *ᵥ (raw n 0 t)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,rays]
    rfl
  rw [e,Matrix.dotProduct_mulVec]
  rfl

def model (n : ℕ) (ab : a < b) (η : ℝ) : Model n a b where
  ab := ab
  P t := rays n η t
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    change Continuous (fun θ => ∑ i : Fin n, coefficients n η j i * raw n 0 (point a b θ) i)
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (coord a b 0 i).cont)
  series v := by
    simp_rw [dot]
    exact (family n ab 0).series (back η v)

theorem detects_all (ab : a < b) (η : ℝ) (v : Space n)
    (h : ∀ t, inner ℝ ((model n ab η).P t) v = 0) : v = 0 := by
  have hz : back η v = 0 := by
    apply detects ab 0
    intro t
    exact (dot η t v).symm.trans (h t)
  have hv : (fun i => v i) = (0 : Fin n → ℝ) := by
    apply Matrix.vecMul_injective_iff_isUnit.mpr (invertible n η)
    dsimp only
    rw [Matrix.zero_vecMul]
    exact congrArg (fun x : Space n => fun i => x i) hz
  ext i
  exact congrFun hv i

def spectrum (d : ℕ) (ab : a < b) (η : ℝ) (j : ℕ) : ℝ :=
  values (symmetric (model (d+2) ab η).cont)
    ⟨min j (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem sorted_spectrum (d : ℕ) (ab : a < b) (η : ℝ) : Antitone (spectrum d ab η) := by
  intro i j h
  exact (symmetric (model (d+2) ab η).cont).eigenvalues_antitone (dim _)
    (show (⟨min i (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (d+2)) ≤
      ⟨min j (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩ from min_le_min_right _ h)

def basis (d : ℕ) (ab : a < b) (η : ℝ) := axes (symmetric (model (d+2) ab η).cont)

theorem action (ab : a < b) (η : ℝ) (i : Fin (d+2)) :
    gram (model (d+2) ab η).cont (basis d ab η i) =
      spectrum d ab η i • basis d ab η i := by
  have eq : spectrum d ab η i = (model (d+2) ab η).eigen i.isLt := by
    unfold spectrum Model.eigen
    congr 1
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  rw [eq]
  simpa only [RCLike.ofReal_real_eq_id,id_eq] using
    (symmetric (model (d+2) ab η).cont).apply_eigenvectorBasis (dim _) i

theorem pos_spectrum (d : ℕ) (ab : a < b) (η : ℝ) (j : ℕ) : 0 < spectrum d ab η j := by
  let i : Fin (d+2) := ⟨min j (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩
  let v := basis d ab η i
  have un : ‖v‖ = 1 := (basis d ab η).orthonormal.1 i
  have g : inner ℝ v (gram (model (d+2) ab η).cont v) = spectrum d ab η j := by
    have ev : gram (model (d+2) ab η).cont v = spectrum d ab η j • v := by
      have e : spectrum d ab η i = spectrum d ab η j := by simp [spectrum,i]
      rw [← e]
      exact action ab η i
    rw [ev,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  by_contra! bad
  have e : (1:ℝ) ≤ ((d+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d+2 by omega)
  have hz : v = 0 := by
    apply detects_all ab η
    intro t
    have w := (model (d+2) ab η).eval (by omega) v t
    rw [g] at w
    exact sq_eq_zero_iff.mp (le_antisymm
      (w.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) bad)) (sq_nonneg _))
  rw [hz,norm_zero] at un
  exact zero_ne_one un

#print axioms detects_all
#print axioms sorted_spectrum
#print axioms pos_spectrum
end
end Passive.Oval
