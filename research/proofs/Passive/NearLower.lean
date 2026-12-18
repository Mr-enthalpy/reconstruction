import Passive.Intersection

namespace Passive.Exterior
noncomputable section
open Polynomial Finset Sensor Principal Real Arc
variable {n k : ℕ} {a b : ℝ}

theorem coord_bound (v : Space n) {M : ℝ} (hn : 0 < n)
    (bd : ∀ i, |v i| ≤ M) : ‖v‖ ≤ n*M := by
  have m := (abs_nonneg _).trans (bd ⟨0,hn⟩)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,mul_pow]
  calc
    _ ≤ ∑ _ : Fin n, M^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using bd i) _
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have p : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

theorem lower (lo : 0 ≤ a) (ab : a < b) (hk : k < n) :
    exp (-(n*rate a b 1)) / (4*(n:ℝ)^3) ≤ √((family n ab 0).eigen hk) := by
  let M := family n ab 0
  let h := symmetric M.cont
  let v := axes h ⟨k,hk⟩
  let L := M.eigen hk
  have hn : 0 < n := by omega
  have p : 0 < L := Arc.positive ab _ hk
  have un : ‖v‖ = 1 := (axes h).orthonormal.1 _
  have ev : gram M.cont v = L • v := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis (dim n) ⟨k,hk⟩
  have g : inner ℝ v (gram M.cont v) = L := by
    rw [ev,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  have bd (z : ℝ) (hz : z ∈ Set.Icc (-b) (-a)) :
      |(poly n v).eval z| ≤ 2*(n:ℝ)*√L := by
    let t : Set.Icc a b := ⟨-z,by constructor <;> linarith [hz.1,hz.2]⟩
    have q := M.eval hn v t
    rw [g] at q
    have eq := value v (-z)
    rw [neg_neg] at eq
    rw [eq,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt p.le]
    apply q.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-1)]) p.le
  have hp : (poly n v).natDegree < n := degree _ hn
  have y := coord_bound v hn (M := (n:ℝ)*(2*(2*n*√L)*exp (n*rate a b 1))) (by
    intro i
    have c := coefficients lo ab hp bd i.val
    have e : (poly n v).coeff i.val = v i :=
      congrFun (readback (coords n v)) i
    rwa [e] at c)
  rw [un] at y
  rw [exp_neg,div_le_iff₀ (by positivity),inv_le_iff_one_le_mul₀ (exp_pos _)]
  change 1 ≤ √L * _ * _
  linarith

#print axioms lower
end
end Passive.Exterior
